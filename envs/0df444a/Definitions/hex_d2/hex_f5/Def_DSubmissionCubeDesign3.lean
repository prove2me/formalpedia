-- Prove2me | Definitions.hex_d2.hex_f5.Def_DSubmissionCubeDesign3
-- name    : DSubmissionCubeDesign3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:47:17.871687+00:00
-- url     : https://prove2.me/theorems/d2f5ce10-8b68-573d-8dd5-f3a3060b0794
-- title:
--   D module Submission.Cube.Design
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_36.hex_a7.Def_DSubmissionCubeDelayed2
import Definitions.hex_f5.hex_4f.Def_DSubmissionAdaptiveNativePreparedPhysicalWalsh
import Definitions.hex_02.hex_a3.Def_DSubmissionMultiscaleClosure3
import Definitions.hex_ac.hex_38.Def_DSubmissionAdaptiveNativeRectangleAxisEnvelope3
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Definitions.hex_4c.hex_54.Def_DSubmissionAdaptiveNativeLinearMiddleTightMargin
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_17.hex_6f.Def_DSubmissionAdaptiveNativePackedMiddleSemantics
import Definitions.hex_6a.hex_f9.Def_DSubmissionAdaptiveNativePackedWalshGauge
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The full-cube Walsh step: RAM design skeleton

Design note: scratch_cube_design.md. This file fixes
1. the physical queries of the cube (`cubeQuery`, the leader's `physicalQuery`
   without the padding identity) and the readout identity `cube_readout`: the
   ingress gauge sign, the three passes and the complement readout give the
   unnormalized Walsh row (from `Algebra.three_pass_proof` and
   `PackedWalshGauge.physical_recover`, proved in `Cube.BankSem.bank_value`);
2. the RAM event table encoding and the event-loop pass program `pass`, generic in
   the four stage programs (`prep`, `mix`, `add`, `fin`), with the per-vertex
   state as three flat tapes of length `2^m` rebuilt by pointer copies;
3. the ledger shape of one bank and the closure of a finished step
   (`Deliverable.bound`, via `Multiscale.Closure.normalized_bound_gen`). -/

namespace Cube.Design
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary Finset Matrix
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data)
open AdaptiveDFT.PackedMiddleSemantics (Row Query signAt)
open AdaptiveDFT.PackedWalshGauge (physicalQuery physical_comm physical_invol address axes Tagged)
noncomputable section

/-! ## 1. Queries and the readout identity -/

/-- The `m` real physical queries (`m` odd, `2t = m+1`). -/
def cubeQuery {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) (j : Fin m) : Query (2 ^ (2 * (m + a) * f)) :=
  physicalQuery a f hm (j.castSucc.cast hm.symm)

theorem cube_comm {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) (i j : Fin m) :
    Commute (cubeQuery a f hm i) (cubeQuery a f hm j) := physical_comm a f hm _ _

theorem cube_invol {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) (j : Fin m) :
    cubeQuery a f hm j * cubeQuery a f hm j = 1 := physical_invol a f hm _

/-! Statements removed: `cube_word` (dropping the padding identity does not change the full
word) is proved as `cube_word_proof` in `Submission/Cube/BankSem.lean`; the readout identity
`cube_readout` (ingress sign, three passes, complement readout give the unnormalized Walsh row)
is proved inline in `Cube.BankSem.bank_value` from `Cube.Algebra.three_pass_proof`,
`cube_word_proof` and `PackedWalshGauge.physical_recover`. -/

/-! ## 2. Event table and the event-loop pass -/

/-- One event: `((mask src, mask dst), (query j, flags))`, flags bit 0 `srcStart`,
bit 1 `dstStart`, bit 2 `dstEnd`. -/
abbrev Ev := p (p w w) (p w w)

def flagCode {m : ℕ} (e : Cube.Schedule.Event (Fin m)) : ℕ :=
  (if e.srcStart then 1 else 0) + (if e.dstStart then 2 else 0) + (if e.dstEnd then 4 else 0)

def encode {m : ℕ} (e : Cube.Schedule.Event (Fin m)) : Ev.T :=
  ((Cube.Schedule.mask m e.edge.src, Cube.Schedule.mask m e.edge.dst), (e.edge.sym.val, flagCode e))

/-- The event table of one pass. -/
def table {m : ℕ} (es : List (Cube.Algebra.Edge (Fin m))) : Tape Ev.T :=
  let l := (Cube.Schedule.events es).map encode
  Tape.tab l.length fun n => l.getD n (((0, 0), (0, 0)) : Ev.T)

/-- A vertex row: `W` labels, one row, `V` coordinates. -/
abbrev RowBank := Bank .left
/-- Per-vertex state: rows, source caches, destination accumulators (tapes of length `2^m`). -/
abbrev St (C A : Ty) := p (a RowBank) (p (a C) (a A))
abbrev Env (Pl : Ty) := p Pl (a Ev)
abbrev PassIn (Pl C A : Ty) := p (Env Pl) (St C A)
abbrev Program := Code false ChildPort

def fst {s x y : Ty} (g : Program s (p x y)) : Program s x := g.comp (.atom .fst)
def snd {s x y : Ty} (g : Program s (p x y)) : Program s y := g.comp (.atom .snd)
def len {s t : Ty} (g : Program s (a t)) : Program s w := g.comp (.atom .len)
def get {s t : Ty} (g : Program s (a t)) (i : Program s w) : Program s t :=
  (g.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (x y : Program s w) : Program s w := (x.fork y).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Program s w := .atom (.lit n)
/-- Zero iff equal. -/
def dist {s : Ty} (x y : Program s w) : Program s w := op .add (op .sub x y) (op .sub y x)
def bit {s : Ty} (x : Program s w) (b : ℕ) : Program s w := op .mod (op .div x (lit (2 ^ b))) (lit 2)
def up1 {s u t : Ty} (g : Program s t) : Program (p s u) t := Code.comp (.atom .fst) g

/-- Rebuild a tape with entry `v` replaced by `x`: `len T` pointer copies, `x`
evaluated once (only on the matching index). -/
def update {s t : Ty} (T : Program s (a t)) (v : Program s w) (x : Program s t) : Program s (a t) :=
  .tab (len T) (.ifz (dist (.atom .snd) (up1 v)) (up1 x) (get (up1 T) (.atom .snd)))

variable {Pl C A : Ty}

/-- Loop-body context: `((env, initial state), (i, state))`. -/
abbrev Ctx (Pl C A : Ty) := p (PassIn Pl C A) (p w (St C A))

def plan : Program (Ctx Pl C A) Pl := fst (fst (.atom .fst))
def evs : Program (Ctx Pl C A) (a Ev) := snd (fst (.atom .fst))
def idx : Program (Ctx Pl C A) w := fst (.atom .snd)
def rows : Program (Ctx Pl C A) (a RowBank) := fst (snd (.atom .snd))
def caches : Program (Ctx Pl C A) (a C) := fst (snd (snd (.atom .snd)))
def accs : Program (Ctx Pl C A) (a A) := snd (snd (snd (.atom .snd)))
def ev : Program (Ctx Pl C A) Ev := get evs idx
def src : Program (Ctx Pl C A) w := fst (fst ev)
def dst : Program (Ctx Pl C A) w := snd (fst ev)
def sym : Program (Ctx Pl C A) w := fst (snd ev)
def flags : Program (Ctx Pl C A) w := snd (snd ev)

/-- One event. Stage programs:
* `prep : (plan, row) ↦ cache`  — root chirp, ingress tree, free source endpoints;
* `mix : ((plan, j), cache) ↦ acc` — free query mixing and charged bundle of query `j`,
  times the pass sign;
* `add : (acc, acc) ↦ acc` — cellwise sum (`MiddleGradeInjectionRAM.addBank 1` per part);
* `fin : (plan, (row, acc)) ↦ row` — free destination endpoints, accumulation,
  egress tree, fold, final chirp, plus the charged part, added to the row. -/
def body (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank) :
    Program (Ctx Pl C A) (St C A) :=
  -- stage 1: the source cache (refreshed at srcStart)
  let caches' : Program (Ctx Pl C A) (a C) :=
    .ifz (bit flags 0) caches (update caches src (.comp (.fork plan (get rows src)) prep))
  let s1 : Program (Ctx Pl C A) (p (Ctx Pl C A) (a C)) := .fork (.atom .id) caches'
  -- stage 2: the event contribution and the new accumulator
  let cnew : Program (p (Ctx Pl C A) (a C)) C := get (.atom .snd) (up1 src)
  let out : Program (p (Ctx Pl C A) (a C)) A := .comp (.fork (.fork (up1 plan) (up1 sym)) cnew) mix
  let acc' : Program (p (Ctx Pl C A) (a C)) A :=
    .ifz (bit (up1 flags) 1) (.comp (.fork (get (up1 accs) (up1 dst)) out) add) out
  let s2 : Program (p (Ctx Pl C A) (a C)) (p (p (Ctx Pl C A) (a C)) A) := .fork (.atom .id) acc'
  -- stage 3: write back; finish the destination at dstEnd
  let L {t : Ty} (g : Program (Ctx Pl C A) t) : Program (p (p (Ctx Pl C A) (a C)) A) t := up1 (up1 g)
  let aNew : Program (p (p (Ctx Pl C A) (a C)) A) A := .atom .snd
  let rows' := .ifz (bit (L flags) 2) (L rows)
    (update (L rows) (L dst) (.comp (.fork (L plan) (.fork (get (L rows) (L dst)) aNew)) fin))
  let s3 : Program (p (p (Ctx Pl C A) (a C)) A) (St C A) :=
    .fork rows' (.fork (snd (.atom .fst)) (update (L accs) (L dst) aNew))
  s1.comp (s2.comp s3)

/-- One pass: loop over the event table from the given state. -/
def pass (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank) :
    Program (PassIn Pl C A) (St C A) :=
  .loop (len (snd (.atom .fst))) (.atom .snd) (body prep mix add fin)

/-- Bills of a pass from per-event bills along a state trace. -/
theorem pass_ok (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank)
    (h : Handler ChildPort) (x : (PassIn Pl C A).T) (v : ℕ → (St C A).T) (W : ℕ → ℕ) (cap : ℕ)
    (h0 : v 0 = x.2) (hN : x.1.2.len ≤ cap)
    (hb : ∀ i < x.1.2.len, ((body prep mix add fin).run h (x, (i, v i))).OK (v (i + 1)) (W i) cap) :
    ((pass prep mix add fin).run h x).OK (v x.1.2.len)
      (5 + (1 + (1 + ∑ i ∈ range x.1.2.len, (W i + 1))) + 1) cap := by
  have hn : ((len (snd (.atom .fst)) : Program (PassIn Pl C A) w).run h x).OK x.1.2.len 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, snd, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay, hN]
  have hi : ((.atom .snd : Program (PassIn Pl C A) (St C A)).run h x).OK (v 0) 1 cap := by
    rw [h0]; exact Bill.one_ok _ _
  exact (hn.pass (f := fun l => ((.atom .snd : Program (PassIn Pl C A) (St C A)).run h x).pass
      (fun y => Bill.steps y (fun i z => (body prep mix add fin).run h (x, (i, z))) l))
    (hi.pass (f := fun y => Bill.steps y (fun i z => (body prep mix add fin).run h (x, (i, z)))
      x.1.2.len) (Bill.native_steps_ok W x.1.2.len cap hN hb))).pay (Nat.zero_le cap)

/-- Per-event bill (shape to be proved from the stage bills): pointer rebuilds of
`2^m` entries for the accumulators every event, for the caches at `srcStart` and
for the rows at `dstEnd`; `prep` at `srcStart`; `mix` always; `add` unless
`dstStart`; `fin` at `dstEnd`. -/
def eventWork (n wPrep wMix wAdd wFin : ℕ) (srcStart dstStart dstEnd : Bool) : ℕ :=
  (if srcStart then wPrep + 40 * (n + 1) else 0) + wMix + (if dstStart then 0 else wAdd) +
    40 * (n + 1) + (if dstEnd then wFin + 40 * (n + 1) else 0) + 400

/-- Value semantics of one event (the RAM counterpart of `Delayed.step`), given
the value functions of the stage programs. -/
def stepVal (prepV : Pl.T → RowBank.T → C.T) (mixV : Pl.T → ℕ → C.T → A.T)
    (addV : A.T → A.T → A.T) (finV : Pl.T → RowBank.T → A.T → RowBank.T)
    (pl : Pl.T) (e : Ev.T) (s : (St C A).T) : (St C A).T :=
  let src := e.1.1
  let dst := e.1.2
  let fl := e.2.2
  let caches' := if fl % 2 = 0 then s.2.1 else
    Tape.tab s.2.1.len fun v => if v = src then prepV pl (s.1.look src RowBank.blank)
      else s.2.1.look v C.blank
  let out := mixV pl e.2.1 (caches'.look src C.blank)
  let acc := if fl / 2 % 2 = 0 then addV (s.2.2.look dst A.blank) out else out
  let rows' := if fl / 4 % 2 = 0 then s.1 else
    Tape.tab s.1.len fun v => if v = dst then finV pl (s.1.look dst RowBank.blank) acc
      else s.1.look v RowBank.blank
  (rows', caches', Tape.tab s.2.2.len fun v => if v = dst then acc else s.2.2.look v A.blank)

/-! Statement removed (`body_ok`, the event bill from the stage bills); proved as `body_ok'`
in `Submission/Cube/LoopProofs.lean` (with the corrected bill `eventWork'`; the skeleton form is
`body_ok_skeleton` there). -/

/-! ## 3. Ledger of one bank and closure -/

/-- Callback widths of one bank: one source list per outgoing run, one charged list
per event, one destination list per incoming run (all rows have one grade row,
so the lists do not depend on the vertex). -/
def bankCalls (nOut nEv nIn : ℕ) (srcCalls edgeCalls dstCalls : List ℕ) : List ℕ :=
  (List.replicate nOut srcCalls).flatten ++ (List.replicate nEv edgeCalls).flatten ++
    (List.replicate nIn dstCalls).flatten

/-! Statement removed (`price_bankCalls`, the price of `bankCalls` splits by blocks); proved
as `Cube.Counting.price_bankCalls_proof` in `Submission/Cube/CountingRuns.lean`. -/

open AdaptiveDFT.AdaptiveRootFreeDriver (Ledger LocalStep OpenWalsh normalized scale entryToll)
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)

/-- What the cube assembly delivers: an open step with its ledger, the local
step theorem and the three eventual margins of `normalized_bound_gen`. -/
structure Deliverable where
  body : OpenWalsh
  ledger : Ledger
  degree : ℕ
  local_step : LocalStep body ledger degree
  rho : ℝ
  setup : ℝ
  weight : ℝ
  C : ℝ
  hrho : 0 ≤ rho
  hC : 0 ≤ C
  hSetup : setup < C
  hMargin : weight + C * Real.sqrt rho < C
  margins : ∀ᶠ k : ℕ in Filter.atTop,
    ((ledger.ordinary k + entryToll k : ℕ) : ℝ) ≤ scale k * squareRootEnvelope setup k ∧
    (∀ i < ledger.count k, logWidth (ledger.width k i) ≤ rho * logWidth k) ∧
    (∑ i ∈ range (ledger.count k), ledger.weight k i) ≤ squareRootEnvelope weight k

theorem Deliverable.bound (D : Deliverable) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized D.ledger k ≤ M * squareRootEnvelope D.C k :=
  Multiscale.Closure.normalized_bound_gen D.ledger D.hrho D.hC D.hSetup D.hMargin D.margins

end
end Cube.Design


