//! `i2vm verify`: is everything of the source in VictoriaMetrics? Reads both, changes neither.
//!
//! ```text
//!   for each chunk (CHUNK, as in a migration: one shard file of InfluxDB, usually a week):
//!     1. read the source      InfluxDB's exporter (CHECK), our decoder, or the other VictoriaMetrics
//!     2. read the target      /api/v1/export
//!     3. compare both, series by series - the same check as after an import (compare.rs)
//! ```
//!
//! How it differs from the check of `migrate` and from `compare`:
//!
//! * **It needs no export folder.** `compare` checks again what *this folder* has imported. `verify`
//!   looks at the data itself, so it also works when the folder is gone, or when something else
//!   did the migration.
//! * **It goes on after a difference**, so the report lists every chunk.
//! * **Chunk by chunk:** only the sums and fingerprints of one chunk are in memory, never its
//!   points (one series at a time is, while it is parsed). With calendar months, a shard file at
//!   the end of a month would have to be read for both months.
//!
//! If the folder of the migration *is* there, what it knows is used unless it is given: the
//! window that was migrated (InfluxDB may have got newer points since, they are not missing), what
//! was left out or renamed, and the db label. See [`Known`].
//!
//! The reports go to `<export folder>/verify`, next to those of the migration and not over them.
//! No `state.json` is written there: for `migrate` it would mean "this is imported already".

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use anyhow::{bail, Context, Result};
use serde_json::json;

use crate::cli::{Check, CommonArgs, CompareArgs, SourceArgs, VmArgs, WindowArgs};
use crate::compare::{self, Report, Truth};
use crate::location::{self, Location};
use crate::migrate::{all_ok, enum_name, holds, without_userinfo, PROGRESS_EVERY};
use crate::native::Bucket;
use crate::progress::{count, dur, now_wall, opt_dur, Throttle};
use crate::state::State;
use crate::timeutil::{self, ns, rfc3339, ChunkSpan, Time};
use crate::vmsource::VmSource;
use crate::{existing, export, import, ramdir, status, stop, view, vmcopy};

/// Folder for the reports, below the export folder.
const FOLDER: &str = "verify";

/// The current run is a verify: a stop needs another hint than for a migration.
static ACTIVE: AtomicBool = AtomicBool::new(false);

pub fn set_active(on: bool) {
    ACTIVE.store(on, Ordering::Relaxed);
}

/// What to do after a stop.
pub fn stop_hint() -> String {
    if ACTIVE.load(Ordering::Relaxed) {
        "verify only reads, so nothing is half done; START goes on where it stopped".into()
    } else {
        ramdir::resume_hint().into()
    }
}

/// Where the reports of a verify go, for the folder of a migration.
pub fn folder(migration: &Path) -> PathBuf {
    migration.join(FOLDER)
}

/// What the folder of the migration knows. Everything is optional: without it, all data in the
/// source is expected in the target, under the names the options say.
struct Known {
    st: State,
}

impl Known {
    fn load(dir: &Path) -> Known {
        let st = State::load(dir).unwrap_or_else(|e| {
            log!("NOTE: what this folder knows about the migration is not used: {e:#}");
            State::default()
        });
        Known { st }
    }

    /// Which source? Only if nothing at all is given: half of one and half of the other would be
    /// a source nobody asked for.
    fn fill_source(&self, src: &mut SourceArgs) {
        let given = src.source_vm_url().is_some()
            || src.bucket_id().is_some()
            || src.bucket().is_some()
            || src.database().is_some();
        if !given {
            self.st.fill_source(src);
        }
        // the same database, only without the retention policy: that one is meant
        if src.database().is_some()
            && src.database() == self.st.database.as_deref()
            && src.retention_policy().is_none()
        {
            src.retention_policy = self.st.retention_policy.clone();
        }
        // the same VictoriaMetrics, only without the selection: that one is meant
        let same =
            |a: &str, b: &str| without_userinfo(a).trim_end_matches('/') == b.trim_end_matches('/');
        if let (Some(url), None, Some(known), Some(sel)) = (
            src.source_vm_url(),
            src.source_match(),
            &self.st.source_vm_url,
            &self.st.source_match,
        ) {
            if same(url, known) {
                log!("SOURCE_MATCH is not set: {sel}, as in the migration");
                src.source_match = Some(sel.clone());
            }
        }
    }

    /// Forget everything if the folder is about another source.
    fn only_if(&mut self, same: bool) {
        if !same && !self.st.chunks.is_empty() {
            log!(
                "NOTE: this export folder belongs to another source, so its settings are not used"
            );
            self.st = State::default();
        }
    }

    /// The rules of the migration, unless others are given.
    fn rules(&self, cmp: &mut CompareArgs) -> Result<()> {
        if cmp.rules().is_empty() && !self.st.rules.is_empty() {
            log!("using the EXCLUDE / RENAME settings of the migration");
            cmp.set_rules(self.st.rules.clone())?;
        }
        Ok(())
    }

    /// START and END of what was migrated, unless given.
    fn window(&self, win: &mut WindowArgs) {
        let time = |t: &Option<String>| timeutil::parse_time(t.as_deref()?).ok();
        let done = self.st.chunks.values().filter(|c| c.imported);
        let spans: Vec<(Time, Time)> = done
            .filter_map(|c| Some((time(&c.start)?, time(&c.end)?)))
            .collect();
        let (Some(from), Some(to)) = (
            spans.iter().map(|s| s.0).min(),
            spans.iter().map(|s| s.1).max(),
        ) else {
            return;
        };
        if win.start().is_none() && win.end().is_none() {
            log!(
                "verifying what was migrated: {} .. {} (START and END change that)",
                rfc3339(from),
                rfc3339(to)
            );
        }
        if win.start().is_none() {
            win.start = Some(rfc3339(from));
        }
        if win.end().is_none() {
            win.end = Some(rfc3339(to));
        }
    }
}

/// The source of the migration, if none is given: then there is nothing to choose.
pub fn fill_source(migration: &Path, src: &mut SourceArgs) {
    if migration.join("state.json").is_file() {
        Known::load(migration).fill_source(src);
    }
}

/// The db label of the migration, if none is given. (`state.json` does not have it, the last
/// status does. Not for runs from the page: there the field shows it already.)
pub fn recall_db(migration: &Path, vm: &mut VmArgs) {
    if vm.vm_db().is_some() {
        return;
    }
    let read = || -> Option<String> {
        let raw = std::fs::read(migration.join("status.json")).ok()?;
        let v: serde_json::Value = serde_json::from_slice(&raw).ok()?;
        Some(v["config"]["target"]["vm_db"].as_str()?.to_owned())
    };
    if let Some(db) = read().filter(|d| !d.is_empty()) {
        log!("using VM_DB={db}, as in the migration");
        vm.vm_db = Some(db);
    }
}

/// The source, opened.
enum Source {
    Influx(Box<(Location, Bucket)>),
    Vm(Box<VmSource>),
}

impl Source {
    fn truth(&self, check: Check) -> Truth<'_> {
        match self {
            Source::Vm(v) => Truth::Vm(v),
            Source::Influx(b) if check == Check::Native => Truth::Native(&b.1),
            Source::Influx(b) => Truth::Influxd(&b.0),
        }
    }
}

/// Verify. `common`: with the folder for the reports; `migration`: the folder a migration may
/// have used. Returns 0 if everything matches, 1 if not.
pub fn run(
    common: &CommonArgs,
    migration: &Path,
    src: &mut SourceArgs,
    win: &WindowArgs,
    vm: &VmArgs,
    cmp: &CompareArgs,
) -> Result<u8> {
    if cmp.check == Check::Off {
        bail!("verify is the check: CHECK=off (or NO_COMPARE) leaves nothing to do. Use influxd or native");
    }
    let (t_run, wall_run) = (Instant::now(), now_wall());
    let (mut win, mut cmp) = (win.clone(), cmp.clone());
    let mut known = Known::load(migration);
    known.fill_source(src);

    // 1. open the source, and find out what of it should be in the target
    status::set_phase("running", "opening the source");
    let (source, what, spans, weight, nothing_there);
    if let Some(v) = VmSource::open(src, vm)? {
        known.only_if(
            known.st.source_vm_url.as_deref() == Some(v.url().as_str())
                && known.st.source_match.as_ref() == Some(&v.selector),
        );
        known.rules(&mut cmp)?;
        known.window(&mut win);
        what = v.describe();
        log!("source: {what}");
        v.flush();
        if v.has_nameless() {
            let w = "The source has series without a metric name. They cannot be chosen by name and are not verified.";
            log!("NOTE: {w}");
            status::warn(w);
        }
        let Some(((start, end), _)) = vmcopy::window(&v, &win)? else {
            log!("NOTE: the source has no points of this selection in this time range");
            return Ok(0);
        };
        let plan = v.plan(start, end, win.chunk, &[])?;
        let names: std::collections::BTreeSet<&String> = plan.iter().flat_map(|p| &p.1).collect();
        let names = vmcopy::wanted(&names.into_iter().cloned().collect::<Vec<_>>(), &cmp);
        import::make_visible(vm);
        nothing_there = matches!(
            stopped(vmcopy::in_target(&v, &names, vm, &cmp, (start, end)))?,
            Ok(None)
        );
        // no sizes from there: weighted by length and number of names
        weight = plan
            .iter()
            .map(|(c, n)| (c.end - c.start).num_seconds().max(1) as u64 * n.len().max(1) as u64)
            .collect::<Vec<u64>>();
        spans = plan.into_iter().map(|p| p.0).collect::<Vec<_>>();
        source = Source::Vm(Box::new(v));
    } else {
        // which files InfluxDB had set aside were imported, too, is in the state as well
        let mut mark = State::default();
        let found = location::resolve(src)?;
        mark.set_location(&found);
        let id = |s: &State| {
            (
                s.bucket_id.clone(),
                s.database.clone(),
                s.retention_policy.clone(),
            )
        };
        known.only_if(id(&mark) == id(&known.st));
        known.rules(&mut cmp)?;
        known.window(&mut win);
        let (loc, aside) = view::with_aside(found, src, &known.st)?;
        view::report(&aside);
        let mut bucket = Bucket::open(&loc)?;
        bucket.choose(&cmp)?;
        what = loc.describe();
        let (start, end) = export::window(src, &win, &bucket)?;
        spans = export::plan_chunks(start, end, win.chunk, &bucket)?;
        weight = spans
            .iter()
            .map(|c| bucket.estimate_bytes(ns(c.start), ns(c.end) - 1).max(1))
            .collect();
        nothing_there = matches!(
            stopped(existing::find(vm, &cmp, &bucket, start, end))?,
            Ok(None)
        );
        source = Source::Influx(Box::new((loc, bucket)));
    }
    let cmp = &cmp;
    let truth = source.truth(cmp.check);
    let from_vm = matches!(source, Source::Vm(_));
    for (k, v) in crate::mapping::describe(&cmp.rules()) {
        log!("{k}: {v}");
    }
    let (Some(first), Some(last)) = (spans.first(), spans.last()) else {
        log!("NOTE: no points in this window - nothing to verify");
        return Ok(0);
    };
    let window = format!("{} .. {}", rfc3339(first.start), rfc3339(last.end));
    log!(
        "verify {what}: {window} per {}, {} against {}. Nothing is written to either side",
        enum_name(&win.chunk),
        truth.name(),
        without_userinfo(&vm.vm_url)
    );
    status::set_config(json!({
        "source": { "kind": if from_vm { "vm" } else { "influx" }, "describe": what },
        "target": { "vm_url": without_userinfo(&vm.vm_url), "vm_db": vm.vm_db(), "basic_auth": vm.vm_user.is_some() },
        "window": { "start": rfc3339(first.start), "end": rfc3339(last.end), "chunk": enum_name(&win.chunk) },
        "check": { "mode": truth.name(), "string_fields": enum_name(&cmp.string_fields), "db_label": cmp.db_label,
            "separator": cmp.separator, "skip_measurement": cmp.skip_measurement,
            "skip_single_field": cmp.skip_single_field, "rel_tol": cmp.rel_tol, "match": cmp.match_selector() },
        "names": crate::mapping::describe(&cmp.rules()),
        "rules": cmp.rules(),
        "export_dir": ramdir::describe(&common.export_dir),
    }));
    let total: u64 = weight.iter().sum();
    status::set_plan(&spans, &weight, total);
    if let Some(t) = import::target(vm) {
        status::vm_held(t);
        log!("VictoriaMetrics holds {}", holds(&t));
    }

    // 2. chunk by chunk
    let mut rep = Report::create(common, cmp, true)?;
    // only for the table in the page, never saved (see the module comment)
    let mut st = State::default();
    let mut tot = Totals::default();
    let mut res = Ok(());
    for (c, w) in spans.iter().zip(&weight) {
        res = one_chunk(c, *w, total, &truth, (vm, cmp), &mut rep, &mut st, &mut tot);
        if res.is_err() {
            tot.open = Some(rfc3339(c.start));
            break;
        }
        if tot.only_missing && nothing_there {
            tot.wrong_target = true;
            break;
        }
        if ramdir::relocate_if_low()? {
            if let Some(p) = common.log_path() {
                crate::logfile::reopen(&p);
            }
            rep.reopen()?;
        }
    }

    // 3. the report, also about a run that was stopped: what was read so far is still true
    let rows = tot.rows(&what, vm, &window, spans.len(), t_run.elapsed(), &wall_run);
    status::set_summary(&rows);
    log!("");
    log!("summary:");
    let width = rows.iter().map(|r| r.0.chars().count()).max().unwrap_or(0);
    for (k, v) in &rows {
        log!("  {k:<width$}  {v}");
    }
    rep.unfinished = res.is_err() || tot.wrong_target;
    let code = rep.finish(Some(&rows))?;
    if let (Err(_), Some(at)) = (&res, &tot.open) {
        log!("NOT finished: everything before {at} was verified, START={at} goes on from there");
    }
    res?;
    if tot.wrong_target {
        bail!(
            "VictoriaMetrics has none of this data. Is VM_URL right ({}), and VM_DB ({})? Stopped after the first \
             chunk with data, the others would look the same",
            without_userinfo(&vm.vm_url),
            vm.vm_db().unwrap_or("not set")
        );
    }
    Ok(code)
}

/// A stop ends the run; any other error in a mere question is only an unknown answer.
fn stopped<T>(r: Result<T>) -> Result<Result<T>> {
    match r {
        Err(e) if e.downcast_ref::<stop::Stopped>().is_some() => Err(e),
        r => Ok(r),
    }
}

#[derive(Default)]
struct Totals {
    chunks: usize,
    /// chunks with differences
    bad: Vec<String>,
    points: u64,
    work: Duration,
    weight: u64,
    /// the only chunks with data so far miss everything
    only_missing: bool,
    seen_data: bool,
    wrong_target: bool,
    /// stopped or failed here
    open: Option<String>,
}

/// Verify one chunk.
#[allow(clippy::too_many_arguments)]
fn one_chunk(
    c: &ChunkSpan,
    weight: u64,
    total: u64,
    truth: &Truth,
    (vm, cmp): (&VmArgs, &CompareArgs),
    rep: &mut Report,
    st: &mut State,
    tot: &mut Totals,
) -> Result<()> {
    stop::check()?;
    let (t, wall) = (Instant::now(), now_wall());
    status::chunk_started(&c.label, weight, 0, false, 0.0);
    // how many points to expect: as many per unit of weight as so far (only for the progress)
    let guess = (tot.weight > 0)
        .then_some(tot.points as f64 / tot.weight as f64 * weight as f64)
        .filter(|g| *g >= 1.0);
    if let Some(g) = guess {
        status::expected_lines(g as u64);
    }
    status::step("check");
    status::set_activity(&format!("{}: reading the source", c.label));
    let mut thr = Throttle::new(PROGRESS_EVERY);
    let exp = compare::expected(truth, cmp, vm.vm_db(), c.start, c.end, &mut |n| {
        status::C.check_lines.store(n, Ordering::Relaxed);
        if thr.ready() {
            let of = guess.map_or(String::new(), |g| format!(" of about {}", count(g)));
            let line = format!(
                "{} read: {} points{of} · {}/s",
                c.label,
                count(n as f64),
                count(n as f64 / t.elapsed().as_secs_f64().max(0.001))
            );
            log!("  {line}");
            status::set_activity(&line);
        }
    })
    .with_context(|| format!("{}: cannot read the source", c.label))?;
    let points: u64 = exp.aggs.values().map(|a| a.count).sum();
    status::step("compare");
    status::set_activity(&format!("{}: comparing with VictoriaMetrics", c.label));
    let read_s = t.elapsed().as_secs_f64();
    let stats = rep
        .compare(vm, cmp, &c.label, c.start, c.end, exp, None, read_s)
        .with_context(|| format!("{}: cannot compare with VictoriaMetrics", c.label))?;
    if !all_ok(&Some(stats.clone())) {
        rep.points(vm, cmp, &c.label, c.start, c.end, truth)?;
        tot.bad.push(c.label.clone());
    }
    if points > 0 && !tot.seen_data {
        tot.seen_data = true;
        tot.only_missing = stats.keys().all(|k| k == "MISSING_IN_VM");
    }
    let took = t.elapsed();
    tot.chunks += 1;
    tot.points += points;
    tot.work += took;
    tot.weight += weight;
    let e = st.chunk(&c.label);
    (e.start, e.end) = (Some(rfc3339(c.start)), Some(rfc3339(c.end)));
    (e.started, e.finished) = (Some(wall), Some(now_wall()));
    // "imported" is what the page's table calls a chunk that is in the target
    e.imported = true;
    e.imported_lines = Some(points);
    e.check_s = Some(took.as_secs_f64());
    e.compare = Some(stats);
    status::sync_state(st);
    status::chunk_finished(weight, took.as_secs_f64(), None, Some(took.as_secs_f64()));
    let left = match total.saturating_sub(tot.weight) {
        0 => "done".to_owned(),
        l => opt_dur(Some(tot.work.mul_f64(l as f64 / tot.weight.max(1) as f64))),
    };
    log!(
        "{}: verified in {} ({}/s) · total ETA {left}",
        c.label,
        dur(took),
        count(points as f64 / took.as_secs_f64().max(0.001))
    );
    Ok(())
}

impl Totals {
    fn rows(
        &self,
        what: &str,
        vm: &VmArgs,
        window: &str,
        of: usize,
        took: Duration,
        begun: &str,
    ) -> Vec<(String, String)> {
        let mut rows: Vec<(String, String)> = Vec::new();
        let mut add = |k: &str, v: String| rows.push((k.to_owned(), v));
        add("Verified", what.to_owned());
        add("Target", without_userinfo(&vm.vm_url));
        add("Window", window.to_owned());
        let rest = if self.chunks < of {
            " - NOT finished"
        } else {
            ""
        };
        add("Chunks", format!("{} of {of} verified{rest}", self.chunks));
        add(
            "Differences",
            match self.bad.len() {
                0 if self.open.is_some() => "none so far".into(),
                0 => "none".into(),
                n => format!("in {n}: {}", self.bad.join(", ")),
            },
        );
        add(
            "Points",
            format!("{} ({})", self.points, count(self.points as f64)),
        );
        add("Time", format!("{} · {begun} → {}", dur(took), now_wall()));
        if let Some(at) = &self.open {
            add("Still open", format!("everything from {at}"));
        }
        rows
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{Chunk, Cli, Command};
    use clap::Parser;

    fn chunk(from: &str, to: &str, imported: bool) -> crate::state::ChunkState {
        crate::state::ChunkState {
            imported,
            start: Some(from.into()),
            end: Some(to.into()),
            ..Default::default()
        }
    }

    fn args(extra: &[&str]) -> (SourceArgs, WindowArgs) {
        let mut a = vec!["i2vm", "verify"];
        a.extend(extra);
        match Cli::parse_from(a).command {
            Command::Verify { src, win, .. } => (src, win.into()),
            _ => unreachable!(),
        }
    }

    fn known() -> Known {
        let mut st = State::default();
        st.bucket_id = Some("b1".into());
        let mut add = |l: &str, c| st.chunks.insert(l.into(), c);
        add(
            "a",
            chunk("2024-01-01T00:00:00Z", "2024-01-08T00:00:00Z", true),
        );
        add(
            "b",
            chunk("2024-01-08T00:00:00Z", "2024-01-12T10:00:00Z", true),
        );
        // stopped in the middle: not a promise that it is there
        add(
            "c",
            chunk("2024-01-12T10:00:00Z", "2024-01-15T00:00:00Z", false),
        );
        Known { st }
    }

    #[test]
    fn the_same_chunks_as_a_migration() {
        assert_eq!(args(&[]).1.chunk, Chunk::Shard);
        assert_eq!(args(&["--chunk", "month"]).1.chunk, Chunk::Month);
        let w = args(&[]).1;
        assert!(!w.force && !w.allow_existing);
    }

    #[test]
    fn the_window_is_what_was_imported() {
        let mut w = args(&[]).1;
        known().window(&mut w);
        assert_eq!(w.start(), Some("2024-01-01T00:00:00Z"));
        assert_eq!(w.end(), Some("2024-01-12T10:00:00Z"));
        // what is given counts
        let mut w = args(&["--end", "2024-01-03T00:00:00Z"]).1;
        known().window(&mut w);
        assert_eq!(w.start(), Some("2024-01-01T00:00:00Z"));
        assert_eq!(w.end(), Some("2024-01-03T00:00:00Z"));
        // a folder without a migration says nothing
        let mut w = args(&[]).1;
        Known {
            st: State::default(),
        }
        .window(&mut w);
        assert_eq!((w.start(), w.end()), (None, None));
    }

    #[test]
    fn the_source_of_the_folder_only_without_another() {
        let mut s = args(&[]).0;
        known().fill_source(&mut s);
        assert_eq!(s.bucket_id(), Some("b1"));
        let mut s = args(&["--source-vm-url", "http://x:8428"]).0;
        known().fill_source(&mut s);
        assert_eq!(s.bucket_id(), None);
        // the same VictoriaMetrics without a selection: that of the migration
        let mut k = known();
        k.st.source_vm_url = Some("http://x:8428".into());
        k.st.source_match = Some("{db=\"PV\"}".into());
        let mut s = args(&["--source-vm-url", "http://me:pw@x:8428/"]).0;
        k.fill_source(&mut s);
        assert_eq!(s.source_match(), Some("{db=\"PV\"}"));
        let mut s = args(&["--source-vm-url", "http://y:8428"]).0;
        k.fill_source(&mut s);
        assert_eq!(s.source_match(), None);
        // the same database without the retention policy
        let mut k = known();
        k.st.database = Some("home".into());
        k.st.retention_policy = Some("autogen".into());
        let mut s = args(&["--database", "home"]).0;
        k.fill_source(&mut s);
        assert_eq!(s.retention_policy(), Some("autogen"));
        let mut s = args(&["--database", "other"]).0;
        k.fill_source(&mut s);
        assert_eq!(s.retention_policy(), None);
        let mut k = known();
        k.only_if(false);
        assert!(k.st.chunks.is_empty() && k.st.bucket_id.is_none());
    }
}
