-- Prove2me | Definitions.hex_36.hex_a7.Def_DSubmissionCubeDelayed2
-- name    : DSubmissionCubeDelayed2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:34:26.811873+00:00
-- url     : https://prove2.me/theorems/36a7a5fc-4642-5faa-8e77-4ba1e3f9fb62
-- title:
--   D module Submission.Cube.Delayed
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_40.hex_8d.Def_DSubmissionCubeSchedule2
import Definitions.hex_bd.hex_40.Def_DSubmissionCubeAlgebra2

set_option autoImplicit false

/-! # Cached sources and delayed destinations simulate the sequential schedule

Design skeleton. Abstract over the row type: `prep` is the query-independent
source side (root chirp, ingress tree, free source endpoints, charged source rows),
`contrib e` the query-specific part of one event (free query mixing, charged
bundle, pass sign), `finish` the query-independent destination side (free
destination endpoints, accumulation, egress tree, fold, final chirp), additive.
The per-event identity `finish (contrib e (prep r)) = apply e r` is what one
single-edge boundary proves (`Cube.Design.edge_rows`).

The cached machine keeps per vertex a row, a cache and a pending accumulator.
At `srcStart` it refreshes the cache from the current row; at `dstStart` it
resets the accumulator; at `dstEnd` it adds `finish acc` to the row.

Invariant (for the event prefix processed so far, at every vertex `v`):
* if `v` is inside an incoming run: `seq v = rows v + finish (acc v)`;
  otherwise `seq v = rows v`;
* if `v` is inside an outgoing run: `cache v = prep (rows v)`;
an outgoing run at `v` never overlaps an incoming run at `v`, and a run is
open exactly between its start and end flags. -/

namespace Cube.Delayed
open Cube.Algebra Cube.Schedule

variable {V Row Cache Acc E : Type*} [DecidableEq V] [AddCommGroup Row] [AddCommGroup Acc]

structure Stages (Row Cache Acc E : Type*) [AddCommGroup Row] [AddCommGroup Acc] where
  prep : Row → Cache
  contrib : E → Cache → Acc
  finish : Acc →+ Row

/-- One event: endpoints, the query data, and the flags. -/
structure Ev (V E : Type*) where
  src : V
  dst : V
  op : E
  srcStart : Bool
  dstStart : Bool
  dstEnd : Bool

structure St (V Row Cache Acc : Type*) where
  rows : V → Row
  cache : V → Cache
  acc : V → Acc

/-- The cached and delayed machine. -/
def step (σ : Stages Row Cache Acc E) (s : St V Row Cache Acc) (ev : Ev V E) :
    St V Row Cache Acc :=
  let c := if ev.srcStart then σ.prep (s.rows ev.src) else s.cache ev.src
  let a := (if ev.dstStart then 0 else s.acc ev.dst) + σ.contrib ev.op c
  { rows := if ev.dstEnd then Function.update s.rows ev.dst (s.rows ev.dst + σ.finish a)
      else s.rows
    cache := Function.update s.cache ev.src c
    acc := Function.update s.acc ev.dst a }

/-- The sequential reference: `x_dst += apply e x_src`. -/
def seqStep (apply : E → Row → Row) (x : V → Row) (ev : Ev V E) : V → Row :=
  Function.update x ev.dst (x ev.dst + apply ev.op (x ev.src))

/-- The flags of `evs` are the run flags of its own incidence sequence:
`srcStart` iff the previous event at the source was not outgoing, `dstStart` iff the
previous event at the destination was not incoming, `dstEnd` iff the next one is not. -/
def FlagsOK (evs : List (Ev V E)) : Prop :=
  ∀ n (h : n < evs.length),
    let ev := evs[n]
    let o (v : V) (x : Ev V E) : Option Bool :=
      if x.src = v then some true else if x.dst = v then some false else none
    ev.src ≠ ev.dst ∧
    (ev.srcStart = decide (((evs.take n).filterMap (o ev.src)).getLast? ≠ some true)) ∧
    (ev.dstStart = decide (((evs.take n).filterMap (o ev.dst)).getLast? ≠ some false)) ∧
    (ev.dstEnd = decide (((evs.drop (n + 1)).filterMap (o ev.dst)).head? ≠ some false))

/-! Statement removed (the simulation theorem `delayed_eq`); proved as `delayed_eq'` in
`Submission/Cube/DelayedProofs.lean`. -/

/-- The cube events of one pass, at the level of subsets. -/
def ofEvents {m : ℕ} {E : Type*} (op : Fin m → E) (es : List (Event (Fin m))) :
    List (Ev (Finset (Fin m)) E) :=
  es.map fun x => ⟨x.edge.src, x.edge.dst, op x.edge.sym, x.srcStart, x.dstStart, x.dstEnd⟩

/-! Statements removed: `events_flagsOK` and `delayed_pass` (one delayed pass is the
edge-ordered pass `runRows`) are proved as `events_flagsOK'` and `delayed_pass'` in
`Submission/Cube/DelayedProofs.lean`. -/

end Cube.Delayed


