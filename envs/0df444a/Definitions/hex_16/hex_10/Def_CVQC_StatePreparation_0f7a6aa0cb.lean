-- Prove2me | Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
-- name    : CVQC_StatePreparation_0f7a6aa0cb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:01:48.048948+00:00
-- url     : https://prove2.me/theorems/16108e3a-ad74-57aa-aef3-71de4223d6fb
-- title:
--   RSP Tag Table Accept
-- statement:
--   - **RSP Tag Table Accept.** Check every original edge, preserving the separate short-report rejection. The edge iterator is the unary row order of the same graph.
--   - **RSP Tag Table Runtime.** Serialize the eight private tag labels for a single retained bank.
--   - **RSP Final Runtime.** The verifier's original final private source decision is uniformly polynomial time on its clipped view and public square-grid parameters.
--   - **RSP Accepted Prefix Keys.** The terminal Bell report occupies the unpaired reply position, so the replay after it retains exactly the same source descriptions.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPTagTableAccept](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagTableAccept.lean), [Lem_QSampVerif_RSPTagTableRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagTableRuntime.lean), [Lem_QSampVerif_RSPFinalRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFinalRuntime.lean), [Lem_QSampVerif_RSPAcceptedPrefixKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAcceptedPrefixKeys.lean), [Lem_QSampVerif_RSPPrivateStage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPrivateStage.lean), [Lem_QSampVerif_RSPTagEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagEffect.lean), [Lem_QSampVerif_RSPRetainedRouting](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedRouting.lean), [Lem_QSampVerif_RSPRetainedRoutingCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedRoutingCompiler.lean), [Lem_QSampVerif_RSPHonestSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestSchedule.lean), [Lem_QSampVerif_RSPHonestScheduleSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestScheduleSupport.lean), [Lem_QSampVerif_RSPHonestBankProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestBankProduct.lean), [Lem_QSampVerif_RSPHonestTapeProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTapeProduct.lean), [Lem_QSampVerif_RSPHonestBankMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestBankMass.lean), [Lem_QSampVerif_RSPPhysicalPrefixReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPhysicalPrefixReplay.lean), [Lem_QSampVerif_RSPHonestCounterLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestCounterLaw.lean), [Lem_QSampVerif_RSPPreparationEnsemble](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPreparationEnsemble.lean), [Lem_QSampVerif_RSPHonestTagSelection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagSelection.lean), [Lem_QSampVerif_RSPAttemptCoinSplit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAttemptCoinSplit.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagTableAccept.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
import Definitions.hex_8e.hex_e7.Def_CVQC_QuantumCircuits_f0bae81584
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_1d.hex_91.Def_CVQC_StatePreparation_6a1ecef70f


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagTableAccept


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic NativeMeasurement

private def cvqcPrivate1_edgeBad {r : ℕ} [NeZero r] (label : RSPTagVertex r × Fin 8 → Axis × Bool)
    (raw : Str) (e : RSPTagEdge r) : Bool :=
  let j := rspTagEdgeReportIndex r e
  !rspTagEdgeAccepted (label (rspTagPort r (e,false))) (label (rspTagPort r (e,true)))
    (raw.getD j false) (raw.getD (j+1) false)

theorem rspTagReplyAccepted_eq_tableDecision (r : ℕ) [NeZero r] (log : RSPAttemptLog) (raw : Str) :
    rspTagReplyAccepted r log raw =
      (decide (8*r^2 ≤ raw.length) && decide (∀ e, cvqcPrivate1_edgeBad (rspTagPrivateLabel r log) raw e = false)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rspTagReplyAccepted, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h e
    let x : Fin r := ⟨e.1.1.val, ZMod.val_lt e.1.1⟩
    let y : Fin r := ⟨e.1.2.val, ZMod.val_lt e.1.2⟩
    have hx : (x.val : ZMod r) = e.1.1 := ZMod.natCast_zmod_val _
    have hy : (y.val : ZMod r) = e.1.2 := ZMod.natCast_zmod_val _
    have h0 := h x y e.2
    rw [hx, hy] at h0
    unfold cvqcPrivate1_edgeBad
    have hE : ((e.1.1,e.1.2),e.2) = e := Prod.eta _
    rw [hE] at h0
    dsimp only
    rw [h0]
    rfl
  · intro h x y i
    have he := h ((x.val,y.val),i)
    unfold cvqcPrivate1_edgeBad at he
    simpa only [Bool.not_not, Bool.not_false] using congrArg Bool.not he

private theorem cvqcPrivate1_tableGuard_program : HasProgram (fun a : Fin 3 → ℕ =>
    if a 1 < 8 * (a 0)^2 then 0 else if a 2 = 0 then 1 else 0) := by
  have hRange : HasProgram (fun a : Fin 3 → ℕ => 8 * (a 0)^2) := by
    simpa only [pow_two] using mul (constant 8) (mul (argument (0 : Fin 3)) (argument 0))
  convert ifLt (argument 1) hRange (constant 0)
    (ifLt (argument 2) (constant 1) (constant 1) (constant 0)) using 1
  funext a
  simp only [Nat.lt_one_iff]

/-- Check every original edge, preserving the separate short-report
rejection. The edge iterator is the unary row order of the same graph. -/
theorem rspTagPrivateTableAccept_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (label : RSPTagVertex r × Fin 8 → Axis × Bool) (raw : Str),
      f (tup [unary r, rspTagPrivateTable r label, raw]) =
        unary (decide (8*r^2 ≤ raw.length) && decide (∀ e, cvqcPrivate1_edgeBad label raw e = false)).toNat := by
  obtain ⟨edge, hEdge, he⟩ := rspTagTableEdge_polytime
  let flipBit := StringTransducers.rewriteBits [] [] (fun b => [!b])
  have hFlip : PolyTimeComputable flipBit := StringTransducers.rewriteBits_polytime ..
  obtain ⟨count, hCount, hc⟩ := countIndexedBits_polytime (hFlip.comp hEdge)
  obtain ⟨guard, hGuard, hg⟩ := cvqcPrivate1_tableGuard_program
  obtain ⟨side, hSide, hS⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨reply, hReply, hR⟩ := tupField_polytime (2 : Fin 3)
  have hEdges : HasProgram (fun a : Fin 1 → ℕ => a 0 * a 0 * 4) :=
    mul (mul (argument 0) (argument 0)) (constant 4)
  obtain ⟨total, hTotal, ht⟩ := hEdges
  let frame := selfDelim ∘ side
  have hFrame : PolyTimeComputable frame := StringTransducers.selfDelim_polytime.comp hSide
  have hId : PolyTimeComputable (id : Str → Str) := by
    have heq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← heq]
    exact StringTransducers.rewriteBits_polytime ..
  let bad := count ∘ (fun w => tup [w, total (frame w)])
  have hBad : PolyTimeComputable bad := hCount.comp (hId.tup2 (hTotal.comp hFrame))
  let size := (fun s : Str => unary s.length) ∘ reply
  let ready (w : Str) := tup [side w, size w, bad w]
  have hReady : PolyTimeComputable ready := by
    apply tuple_polytime [side, size, bad]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hSide
    · exact unaryLength_polytime.comp hReply
    · exact hBad
  refine ⟨guard ∘ ready, hGuard.comp hReady, ?_⟩
  intro r hz label raw
  let table := rspTagPrivateTable r label
  let w := tup [unary r, table, raw]
  let m := r*r*4
  let p (i : ℕ) : Bool := if h : i < m then cvqcPrivate1_edgeBad label raw ((rspTagEdgeOrder r).symm ⟨i,h⟩) else false
  let errors := ((List.range m).filter p).length
  have hSideEq : side w = unary r := hS ![unary r, table, raw]
  have hReplyEq : reply w = raw := hR ![unary r, table, raw]
  have hTotalEq : total (frame w) = unary m := by
    change total (selfDelim (side w)) = _
    rw [hSideEq]
    simpa [input, List.ofFn_succ, tup, m] using ht ![r]
  have hBadEq : bad w = unary errors := by
    change count (tup [w, total (frame w)]) = _
    rw [hTotalEq]
    apply hc w m p
    intro i hi
    let e := (rspTagEdgeOrder r).symm ⟨i,hi⟩
    have heIdx : (rspTagEdgeOrder r e).val = i := by simp [e]
    have hEdgeEq := he r label raw e
    dsimp only at hEdgeEq
    rw [heIdx] at hEdgeEq
    change flipBit (edge (tup [w, unary i])) = _
    rw [hEdgeEq]
    simp only [p, dif_pos hi]
    rfl
  have hZero : errors = 0 ↔ ∀ e, cvqcPrivate1_edgeBad label raw e = false := by
    constructor
    · intro h e
      let k := rspTagEdgeOrder r e
      have hn : ((List.range m).filter p) = [] := List.length_eq_zero_iff.mp h
      have hNo : p k.val ≠ true := by
        intro hp
        have hm : k.val ∈ (List.range m).filter p := List.mem_filter.mpr ⟨List.mem_range.mpr k.isLt, hp⟩
        rw [hn] at hm
        exact List.not_mem_nil hm
      have he : p k.val = cvqcPrivate1_edgeBad label raw e := by simp [p,k,m]
      exact Bool.eq_false_iff.mpr (he ▸ hNo)
    · intro h
      change ((List.range m).filter p).length = 0
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨hk, htrue⟩ := List.mem_filter.mp hk
      have hk' : k < m := List.mem_range.mp hk
      rw [show p k = false by simp only [p, dif_pos hk', h]] at htrue
      exact Bool.noConfusion htrue
  change guard (ready w) = _
  simp only [ready, size, Function.comp_apply, hSideEq, hReplyEq, hBadEq]
  rw [show guard (tup [unary r, unary raw.length, unary errors]) = _ from hg ![r,raw.length,errors]]
  apply congrArg unary
  change (if raw.length < 8*r^2 then 0 else if errors = 0 then 1 else 0) = _
  by_cases hShort : raw.length < 8*r^2
  · simp only [if_pos hShort, decide_eq_false (Nat.not_le_of_gt hShort), Bool.false_and, Bool.toNat_false]
  · by_cases hAll : ∀ e, cvqcPrivate1_edgeBad label raw e = false
    · simp only [if_neg hShort, decide_eq_true (Nat.le_of_not_gt hShort), decide_eq_true hAll,
        Bool.true_and, Bool.toNat_true, if_pos (hZero.mpr hAll)]
    · have hBadZero : errors ≠ 0 := fun he => hAll (hZero.mp he)
      simp only [if_neg hShort, decide_eq_true (Nat.le_of_not_gt hShort), decide_eq_false hAll,
        Bool.true_and, Bool.toNat_false, if_neg hBadZero]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagTableRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity
open HonestSourceEval NativeMeasurement

/-- Serialize the eight private tag labels for a single retained bank. -/
def tagBankRecord (record : RSPRetainedPreparation) : Str :=
  tup ([] :: List.ofFn (fun port : Fin 8 => rspTagLabelCode (record.axes port.succ, record.label port.succ)))

private theorem cvqcPrivate2_chronologicalTagTable (r : ℕ) [NeZero r] (log : RSPAttemptLog)
    (hSize : log.retained.length = r*r) :
    tup (log.retained.reverse.map tagBankRecord) = rspTagPrivateTable r (rspTagPrivateLabel r log) := by
  unfold rspTagPrivateTable
  apply congrArg tup
  apply List.ext_getElem
  · simp only [List.length_map,List.length_reverse,List.length_ofFn,hSize]
  · intro i hi hj
    have hIndex : i < log.retained.reverse.length := by simpa only [List.length_map] using hi
    have hVertex : i < r*r := by simpa only [List.length_reverse,hSize] using hIndex
    let vertex := (rspTagVertexOrder r).symm ⟨i,hVertex⟩
    let record := log.retained.reverse[i]'hIndex
    rw [List.getElem_map,List.getElem_ofFn]
    change tagBankRecord record = tup ([] :: List.ofFn (fun j => rspTagLabelCode (rspTagPrivateLabel r log (vertex,j))))
    have hPort (j : Fin 8) : rspTagPrivateLabel r log (vertex,j) = (record.axes j.succ,record.label j.succ) := by
      unfold rspTagPrivateLabel
      rw [← rspTagVertexOrder_index r vertex, show rspTagVertexOrder r vertex = ⟨i,hVertex⟩ from Equiv.apply_symm_apply _ _]
      dsimp only
      rw [List.getElem?_eq_getElem hIndex]
    simp only [tagBankRecord,hPort]

/-- Serialize the private tag rows in original chronological order. -/
def rspLoggedTagRows (log : RSPAttemptLog) : List Str :=
  log.retained.reverse.map tagBankRecord

theorem rspLoggedTagRows_eq_table (r : ℕ) [NeZero r] (log : RSPAttemptLog)
    (hSize : log.retained.length = r*r) :
    tup (rspLoggedTagRows log) = rspTagPrivateTable r (rspTagPrivateLabel r log) :=
  cvqcPrivate2_chronologicalTagTable r log hSize

/-- Reconstruct the private full tag table directly from the original
clipped view and the tape-selected attempts, in chronological vertex order. -/
theorem rspVerifierTagTable_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits r : ℕ) [NeZero r] (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → modes.length = r*r →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        r*r ≤ log.retained.length →
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          rspTagPrivateTable r (rspTagPrivateLabel r log) := by
  obtain ⟨f,hf,hs⟩ := rspVerifierRetainedRows_polytime hS tagBankRecord (rspIndexedTagBank_polytime hS)
  refine ⟨f,hf,?_⟩
  intro V input tr C₀ d κ L bits r hz modes tape code hC hd hdK hGrid raw log hAdequate
  have hEnough : modes.length ≤ log.retained.length := hGrid.le.trans hAdequate
  have hUpper : log.retained.length ≤ modes.length := by
    unfold log
    rw [rspVerifierPrefixLog_eq_indexed]
    simp only [rspIndexedLog,List.length_reverse,List.length_map,rspKeptIndices_count]
    exact Nat.min_le_left _ _
  have hSize : log.retained.length = r*r := le_antisymm (hUpper.trans hGrid.le) hAdequate
  calc
    _ = tup (log.retained.reverse.map tagBankRecord) := hs V input tr C₀ d κ L bits modes tape code hC hd hdK hEnough
    _ = _ := cvqcPrivate2_chronologicalTagTable r log hSize

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFinalRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate3_outputGate_program : HasProgram (fun a : Fin 4 → ℕ =>
    if a 1 = 2*a 0+1 ∧ 0 < a 2 then a 3 else 0) := by
  have expected : HasProgram (fun a : Fin 4 → ℕ => 2*a 0+1) :=
    add (mul (constant 2) (argument 0)) (constant 1)
  have seen : HasProgram (fun a : Fin 4 → ℕ => a 1) := argument 1
  have hGate := ifLt seen expected (constant 0) (ifLt expected seen (constant 0)
    (ifLt (constant 0) (argument 2) (argument 3) (constant 0)))
  convert hGate using 1
  funext a
  by_cases hEarly : a 1 < 2*a 0+1
  · simp [hEarly, Nat.ne_of_lt hEarly]
  · by_cases hLate : 2*a 0+1 < a 1
    · simp [hEarly, hLate, Nat.ne_of_gt hLate]
    · have hh : a 1 = 2*a 0+1 := by omega
      simp [hh]

/-- The verifier's original final private source decision is uniformly
polynomial time on its clipped view and public square-grid parameters. -/
theorem rspVerifierAccepted_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits r : ℕ) [NeZero r] (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → modes.length = r*r →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        f (rspVerifierRuntimeInput C₀ d κ L bits r modes tape code (V.view input tape tr)) =
          unary (rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw).toNat := by
  obtain ⟨round, hRound, hr⟩ := verifierTranscriptLength_polytime
  obtain ⟨div, hDiv, hdv⟩ := UnaryVariableDivision.quotient_polytime
  obtain ⟨quota, hQuota, hN⟩ := rspAttemptCount_program
  obtain ⟨score, hScore, hs⟩ := rspVerifierCounterChecks_polytime hS
  obtain ⟨table, hTable, ht⟩ := rspVerifierTagTable_polytime hS
  obtain ⟨check, hCheck, hc⟩ := rspTagPrivateTableAccept_polytime
  obtain ⟨getReply, hGetReply, hR⟩ := rspVerifierIndexedReply_polytime
  obtain ⟨gate, hGate, hg⟩ := cvqcPrivate3_outputGate_program
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose getParam hGetParam hP using (fun j : Fin 7 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  let two := StringTransducers.rewriteBits [] (unary 2) (fun b => [b])
  let current := round ∘ field 4
  have hCurrent : PolyTimeComputable current := hRound.comp (hField 4)
  let n := div ∘ two ∘ frame ∘ current
  have hHalf : PolyTimeComputable n := hDiv.comp ((StringTransducers.rewriteBits_polytime ..).comp
    ((TicketWordAssembly.affineField_polytime _ _).comp hCurrent))
  let param (j : Fin 7) := getParam j ∘ field 0
  have hParam (j : Fin 7) : PolyTimeComputable (param j) := (hGetParam j).comp (hField 0)
  let args (w : Str) := tup [param 0 w,param 1 w,param 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [param 0, param 1, param 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals apply hParam
  let total := quota ∘ args
  have hTotal : PolyTimeComputable total := hQuota.comp hArgs
  let ctx (w : Str) := tup [field 0 w,field 2 w,field 3 w,field 4 w]
  have hCtx : PolyTimeComputable ctx := by
    apply tuple_polytime [field 0,field 2,field 3,field 4]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals apply hField
  let record (w : Str) := tup [ctx w, n w]
  have hRecord : PolyTimeComputable record := hCtx.tup2 hHalf
  let doubled := StringTransducers.rewriteBits [] [] (fun _ => [true,true])
  have hDoubled : PolyTimeComputable doubled := StringTransducers.rewriteBits_polytime ..
  let actualReport := getReply ∘ (fun w => tup [doubled (total w),field 4 w])
  have hActualReport : PolyTimeComputable actualReport := hGetReply.comp ((hDoubled.comp hTotal).tup2 (hField 4))
  let edgesArgs (w : Str) := tup [field 1 w,table (record w),actualReport w]
  have hEdgesArgs : PolyTimeComputable edgesArgs := by
    apply tuple_polytime [field 1,table ∘ record,actualReport]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hTable.comp hRecord
    · exact hActualReport
  let passed := score ∘ record
  let tags := (fun w : Str => unary w.length) ∘ check ∘ edgesArgs
  let gateArgs (w : Str) := tup [total w,current w,passed w,tags w]
  have hGateArgs : PolyTimeComputable gateArgs := by
    apply tuple_polytime [total,current,passed,tags]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hTotal
    · exact hCurrent
    · exact hScore.comp hRecord
    · exact unaryLength_polytime.comp (hCheck.comp hEdgesArgs)
  refine ⟨gate ∘ gateArgs, hGate.comp hGateArgs, ?_⟩
  intro V input tr C₀ d κ L bits r hz modes tape code cp dp dk grid
  let K := modes.length
  let N := rspAttemptCount C₀ K d
  let H := rspReplayHeader C₀ K d κ L bits tape
  let view := V.view input tape tr
  let w := rspVerifierRuntimeInput C₀ d κ L bits r modes tape code view
  let raw := tr.map fun p => p.2.take (V.msgBound input)
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
  let scoreBit := rspAttemptChecks C₀ d K log
  let fargs : Fin 5 → Str := ![H,unary r,rspModeWord modes,code,view]
  have hGet (j : Fin 5) : field j w = fargs j := hF j fargs
  have hCur : current w = unary tr.length := by
    change round (field 4 w) = _
    rw [hGet]
    exact hr V input tape tr
  have hTotalEq : total w = unary N := by
    have hParamEq (j : Fin 7) : param j w = (![unary C₀,unary K,unary d,unary κ,unary L,unary bits,tape] : Fin 7 → Str) j := by
      dsimp only [param, Function.comp_apply]
      rw [hGet]
      exact hP j ![unary C₀,unary K,unary d,unary κ,unary L,unary bits,tape]
    dsimp only [total, args, Function.comp_apply]
    simp only [hParamEq]
    exact hN ![C₀,K,d]
  have hHalfEq : n w = unary (tr.length/2) := by
    dsimp only [n,Function.comp_apply,frame]
    rw [hCur,TicketWordAssembly.affineField_spec,Nat.one_mul,Nat.add_zero]
    have he : two (encNat tr.length) = encNat tr.length ++ unary 2 := by simp [two,StringTransducers.rewriteBits]
    rw [he]
    exact hdv _ _
  have hRecordEq : record w = rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code view := by
    simp only [record,ctx,hGet,hHalfEq]
    rfl
  have hPassedEq : passed w = unary scoreBit.toNat := by
    change score (record w) = _
    rw [hRecordEq]
    exact hs V input tr C₀ d κ L bits modes tape code cp dp dk
  have hRaw : raw.length = tr.length := by simp [raw]
  let weight := (check (edgesArgs w)).length
  change gate (gateArgs w) = _
  simp only [gateArgs,hTotalEq,hCur,hPassedEq,tags,Function.comp_apply]
  change gate (tup [unary N,unary tr.length,unary scoreBit.toNat,unary weight]) = _
  rw [show gate (tup [unary N,unary tr.length,unary scoreBit.toNat,unary weight]) = _ from
    hg ![N,tr.length,scoreBit.toNat,weight]]
  apply congrArg unary
  change (if tr.length = 2*N+1 ∧ 0 < scoreBit.toNat then weight else 0) =
    (rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw).toNat
  by_cases hDone : tr.length = 2*N+1
  · have hLen : raw.length = 2*N+1 := hRaw.trans hDone
    have hCrop : raw.take (2*N) = raw.take (2*(raw.length/2)) := by rw [hLen]; congr 1; omega
    have hLog : rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape (raw.take (2*N)) = log := by
      rw [hCrop]
      exact rspVerifierPrefixLog_take_even S κ L bits C₀ d modes _ tape raw
    have hAccept : rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw =
        (scoreBit && rspTagReplyAccepted r log (raw.getD (2*N) [])) := by
      unfold rspVerifierAccepted
      change (decide (raw.length = 2*N+1) && rspAttemptChecks C₀ d K
        (rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape (raw.take (2*N))) &&
        rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape
          (raw.take (2*N))) (raw.getD (2*N) [])) = _
      simp only [hLen, decide_true, Bool.true_and, hLog, scoreBit]
    rw [hAccept]
    cases hPass : scoreBit
    · simp [hDone]
    · have hAdeq : r*r ≤ log.retained.length := by
        have hAll : rspAttemptChecks C₀ d K log = true := hPass
        have hEnough : K ≤ log.retained.length := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hAll).1
        exact (show r*r = K from grid.symm).le.trans hEnough
      have hTableEq : table (record w) = rspTagPrivateTable r (rspTagPrivateLabel r log) := by
        rw [hRecordEq]
        exact ht V input tr C₀ d κ L bits r modes tape code cp dp dk grid hAdeq
      have hReportEq : actualReport w = raw.getD (2*N) [] := by
        dsimp only [actualReport, Function.comp_apply]
        rw [hTotalEq,show field 4 w = view from hGet 4]
        have he : doubled (unary N) = unary (2*N) := by
          simp only [doubled,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil,List.flatMap_replicate]
          change (List.replicate N (List.replicate 2 true)).flatten = List.replicate (2*N) true
          rw [List.flatten_replicate_replicate,Nat.mul_comm N 2]
        rw [he]
        have hi : 2*N < tr.length := by omega
        have hi' : 2*N < raw.length := hi.trans_eq hRaw.symm
        rw [hR V input tape tr (2*N) hi,List.getD_eq_getElem raw [] hi',List.getElem_map]
      have hWeight : weight = (rspTagReplyAccepted r log (raw.getD (2*N) [])).toNat := by
        dsimp only [weight,edgesArgs]
        rw [show field 1 w = unary r from hGet 1,hTableEq,hReportEq]
        rw [hc r (rspTagPrivateLabel r log) (raw.getD (2*N) []), ← rspTagReplyAccepted_eq_tableDecision]
        simp [unary]
      simp [hDone,hWeight]
  · have hm : raw.length ≠ 2*N+1 := fun h => hDone (hRaw.symm.trans h)
    have hFalse : rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw = false := by
      unfold rspVerifierAccepted
      change (decide (raw.length = 2*N+1) && _ && _) = false
      simp [hm]
    rw [hFalse, if_neg (fun h => hDone h.1)]
    rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPAcceptedPrefixKeys


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity

private theorem cvqcPrivate4_rspCompletedReplies_takeEven (raw : List Str) (n : ℕ) :
    rspCompletedReplies (raw.take (2*n)) = (rspCompletedReplies raw).take n := by
  induction n generalizing raw with
  | zero => rfl
  | succ n ih =>
    cases raw with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil =>
        rw [show 2*(n+1) = 2*n+1+1 by omega]
        simp [rspCompletedReplies]
      | cons second rest =>
        rw [show 2*(n+1) = 2*n+1+1 by omega]
        simp only [List.take_succ_cons,rspCompletedReplies,ih]

/-- The terminal Bell report occupies the unpaired reply position, so
the replay after it retains exactly the same source descriptions. -/
theorem rspVerifierPrefixLog_takeBeforeTag (S : QFHEScheme) (κ L bits C₀ d : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) (n : ℕ) (hLen : raw.length ≤ 2*n+1) :
    rspVerifierPrefixLog S κ L bits C₀ d modes decode coins (raw.take (2*n)) =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw := by
  have hPairs : (rspCompletedReplies raw).length ≤ n := by rw [rspCompletedReplies_length]; omega
  simp only [rspVerifierPrefixLog,rspPrefixRows,cvqcPrivate4_rspCompletedReplies_takeEven,List.take_of_length_le hPairs]

/-- Acceptance certifies a full retained bank, including when the same
physical source prefix is used for reconstructing later MBQC keys. -/
theorem rspVerifierAccepted_fullRetained (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (h : rspVerifierAccepted S κ L bits C₀ d r modes decode coins raw = true) :
    (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).retained.length = modes.length := by
  unfold rspVerifierAccepted at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,rspAttemptChecks] at h
  have hp := h.1.2.1
  have hLen := h.1.1
  rw [rspVerifierPrefixLog_takeBeforeTag S κ L bits C₀ d modes decode coins raw (rspAttemptCount C₀ modes.length d) hLen.le] at hp
  have hBound := (rspReplayAttempts_invariants decode C₀ d modes RSPAttemptLog.empty
    (rspPrefixRows S κ L bits coins raw) (by simp [RSPAttemptLog.empty]) (by decide) (by decide)).1
  exact le_antisymm hBound hp

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPrivateStage


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval

/-- Generate the source request from the verifier's original common input
and its private setup, with the original clipped reports. -/
theorem rspPrivateStageNext_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) (x tape : Str) (tr : List (Str × Str)),
        setup (V.view x tape tr) = p.encode → p.Valid →
        f (V.view x tape tr) = rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x)) := by
  obtain ⟨attach,hAttach,ha⟩ := RSPPublicSetup.runtimeInputFromSetup_polytime hSetup
  obtain ⟨next,hNext,hn⟩ := rspVerifierNext_polytime hS
  refine ⟨next ∘ attach,hNext.comp hAttach,?_⟩
  intro V p x tape tr hP hValid
  obtain ⟨hCalibration,hD,hK,_,_⟩ := hValid
  change next (attach (V.view x tape tr)) = _
  rw [ha V p x tape tr hP]
  exact hn V x tr p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode hCalibration hD hK

/-- Read source acceptance from the original source prefix after the MBQC
or authenticated evaluation phases have appended additional reports. -/
theorem rspPrivateStageAccepted_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) [NeZero p.side] (x tape : Str) (tr : List (Str × Str)) (sourceRounds : ℕ),
        let past := tr.take sourceRounds
        setup (V.view x tape past) = p.encode → p.Valid →
        f (tup [unary sourceRounds,V.view x tape tr]) = unary
          (rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) tape (past.map fun (row : Str × Str) => row.2.take (V.msgBound x))).toNat := by
  obtain ⟨shorten,hShorten,hp⟩ := verifierPrefixView_polytime
  obtain ⟨attach,hAttach,ha⟩ := RSPPublicSetup.runtimeInputFromSetup_polytime hSetup
  obtain ⟨check,hCheck,hc⟩ := rspVerifierAccepted_polytime hS
  refine ⟨check ∘ attach ∘ shorten,hCheck.comp (hAttach.comp hShorten),?_⟩
  intro V p hSide x tape tr sourceRounds past hP hValid
  obtain ⟨hCalibration,hD,hK,_,hGrid⟩ := hValid
  change check (attach (shorten (tup [unary sourceRounds,V.view x tape tr]))) = _
  rw [hp V x tape tr sourceRounds,ha V p x tape past hP]
  exact hc V x past p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode hCalibration hD hK hGrid

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagEffect


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Matrix ComplexOrder Classical

noncomputable section

/-- The exact effect on a native round's incoming state, with its fixed
classical message and the verifier's report predicate. -/
def nativeRoundEffect {n : ℕ} (step : RoundStep n) (message : Str) (accept : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  let U := reportRows (step.responseMatrix message) (fun x => accept (step.outW.map x))
  Uᴴ * U

theorem nativeRoundEffect_bounded {n : ℕ} (step : RoundStep n) (message : Str) (accept : Str → Bool) :
    IndependentEnsembleHybrid.IsEffect (nativeRoundEffect step message accept) := by
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  let U := step.responseMatrix message
  let P := nativeRoundEffect step message accept
  let Q := nativeRoundEffect step message (fun raw => !accept raw)
  have hId : Uᴴ * U = 1 := by
    ext i j
    have h := congrFun (congrFun (step.responseMatrix_unitary message) i) j
    by_cases he : i = j
    · simpa only [Matrix.one_apply, he, if_true] using h
    · simpa only [Matrix.one_apply, he, if_false] using h
  have hSum : P + Q = 1 := by
    rw [← hId]
    ext i j
    simp only [P, Q, nativeRoundEffect, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      reportRows, Matrix.of_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : accept (step.outW.map x) = true
    · simp [h, U]
    · simp [Bool.eq_false_of_not_eq_true h, U]
  exact ⟨Matrix.posSemidef_conjTranspose_mul_self _, (eq_sub_of_add_eq' hSum) ▸
    Matrix.posSemidef_conjTranspose_mul_self _⟩

theorem project_summed_reports {n : ℕ} (readout : List (Fin n)) (accept : Str → Bool) (ψ : QState n) :
    (∑ a : Qubits readout.length, if accept (List.ofFn a) then bornWeight (project readout a ψ) else 0) =
      ∑ x, if accept (readout.map x) then ‖ψ x‖ ^ 2 else 0 := by
  let observed (x : Qubits n) : Qubits readout.length := x ∘ readout.get
  have hProj (a : Qubits readout.length) (x : Qubits n) : project readout a ψ x =
      if observed x = a then ψ x else 0 := by
    unfold project
    apply if_congr _ rfl rfl
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have hWord (x : Qubits n) : List.ofFn (observed x) = readout.map x := by
    unfold observed
    rw [← List.map_ofFn, show List.ofFn readout.get = readout from List.ofFn_getElem]
  have hExpand (a : Qubits readout.length) :
      (if accept (List.ofFn a) then bornWeight (project readout a ψ) else 0) =
        ∑ x, if observed x = a then (if accept (List.ofFn a) then ‖ψ x‖ ^ 2 else 0) else 0 := by
    simp only [bornWeight, hProj]
    by_cases h : accept (List.ofFn a) = true
    · simp only [h, if_true]
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp
    · simp only [Bool.eq_false_of_not_eq_true h, Bool.false_eq_true, if_false, ite_self, Finset.sum_const_zero]
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (observed x)]
  · rw [if_pos rfl, hWord]
  · intro a _ ha
    rw [if_neg (Ne.symm ha)]
  · simp

/-- The positive effect computes the physical probability of acceptance of the
literal projected report, including all raw reply lengths and ordering. -/
theorem nativeRoundEffect_evaluate {n : ℕ} (step : RoundStep n) (message : Str) (accept : Str → Bool)
    (ψ : QState n) :
    (quad (nativeRoundEffect step message accept) ψ).re =
      ∑ a : Qubits step.outW.length, if accept (List.ofFn a) then bornWeight
        (project step.outW a (runLayered step.circ (loadX step.inW (padEnc message) ψ))) else 0 := by
  let U := step.responseMatrix message
  let V := reportRows U (fun x => accept (step.outW.map x))
  let o := runLayered step.circ (loadX step.inW (padEnc message) ψ)
  let v := V *ᵥ ψ
  have hVec (x : Qubits n) : v x = if accept (step.outW.map x) then o x else 0 := by
    have he := congrFun (step.responseMatrix_mulVec message ψ) x
    change (U *ᵥ ψ) x = o x at he
    unfold v V
    by_cases h : accept (step.outW.map x) = true
    · simpa only [Matrix.mulVec, dotProduct, reportRows, Matrix.of_apply, h, if_true] using he
    · simp only [Matrix.mulVec, dotProduct, reportRows, Matrix.of_apply,
        Bool.eq_false_of_not_eq_true h, Bool.false_eq_true, if_false, zero_mul, Finset.sum_const_zero]
  have hQuad : quad (nativeRoundEffect step message accept) ψ = star v ⬝ᵥ v := by
    change star ψ ⬝ᵥ ((Vᴴ * V) *ᵥ ψ) = star (V *ᵥ ψ) ⬝ᵥ (V *ᵥ ψ)
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  rw [hQuad, project_summed_reports]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hVec]
  split
  · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  · simp

variable {r : ℕ} [NeZero r]

/-- The global tag effect on the abstract attempt data, using the same
chronological ports and accepted reply predicate as the physical round. -/
def rspStaticTagEffect {n : ℕ} (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) : Matrix (Qubits n) (Qubits n) ℂ :=
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  nativeRoundEffect (rspTagNativeStep r ports) [] (rspTagReplyAccepted r log)

theorem rspStaticTagEffect_bounded {n : ℕ} (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) :
    IndependentEnsembleHybrid.IsEffect (rspStaticTagEffect log hKeep hb hn bank) :=
  nativeRoundEffect_bounded _ _ _

theorem empty_load {n : ℕ} (ψ : QState n) : loadX [] (padEnc []) ψ = ψ := by
  have hMask (j : Fin n) : xmask [] (padEnc []) j = false := rfl
  funext x
  change ψ (fun j => xor (x j) (xmask [] (padEnc []) j)) = ψ x
  apply congrArg ψ
  funext j
  rw [hMask, Bool.xor_false]

set_option maxHeartbeats 700000 in
/-- Every exact ideal retained product passes the joint tag effect with its
entire Born mass. Unused data and relative phases remain unrestricted. -/
theorem rspStaticTagEffect_honest {n : ℕ} (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x) :
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    (quad (rspStaticTagEffect log hKeep hb hn bank) input).re = bornWeight input := by
  let input := chronologicalBankInput r log hKeep hb hn bank unused
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let step := rspTagNativeStep r ports
  let ζ := runLayered step.circ input
  change (quad (nativeRoundEffect step [] (rspTagReplyAccepted r log)) input).re = _
  rw [nativeRoundEffect_evaluate, project_summed_reports]
  have hLoad : loadX step.inW (padEnc []) input = input := empty_load input
  have hMass : bornWeight ζ = bornWeight input := runLayered_preserves_born_weight step.circ input
  rw [hLoad, ← hMass]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ζ x = 0
  · change (if rspTagReplyAccepted r log (step.outW.map x) then ‖ζ x‖ ^ 2 else 0) = ‖ζ x‖ ^ 2
    simp [hx]
  · exact if_pos (chronologicalTagReport_accepted r log hKeep hb hn bank unused hUnused x hx)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedRouting


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity

section Routing

variable {I : Type} {n : ℕ} (source output : I ↪ Fin n)
variable (disjoint : ∀ i j, source i ≠ output j)

/-- Move each retained computation qubit to its fixed public output wire
using three native CNOT instructions per selected vertex. -/
def retainedRouteWord (vertices : List I) : List (Instr n) :=
  vertices.flatMap fun i => brickworkSwap (source i) (output i) (disjoint i i)

/-- The physical routing acts as simultaneous transpositions on the chosen
source and output pairs. -/
def retainedRoutePerm : List I → Equiv.Perm (Fin n)
  | [] => 1
  | i :: is => retainedRoutePerm is * Equiv.swap (source i) (output i)

theorem retainedRouteWord_run (vertices : List I) (ψ : QState n) :
    runLayer (retainedRouteWord source output disjoint vertices) ψ =
      permuteCircuitState (retainedRoutePerm source output vertices) ψ := by
  induction vertices generalizing ψ with
  | nil => exact (permuteCircuitState_one ψ).symm
  | cons i is ih =>
    change runLayer (brickworkSwap (source i) (output i) (disjoint i i) ++
      retainedRouteWord source output disjoint is) ψ =
        permuteCircuitState (retainedRoutePerm source output is * Equiv.swap (source i) (output i)) ψ
    rw [show runLayer (_ ++ _) ψ = runLayer (retainedRouteWord source output disjoint is)
      (runLayer (brickworkSwap (source i) (output i) (disjoint i i)) ψ) from List.foldl_append ..,
      brickworkSwap_run, ih, permuteCircuitState_mul]

theorem retainedRoutePerm_off (vertices : List I) (w : Fin n)
    (hSrc : ∀ i ∈ vertices, w ≠ source i) (hOut : ∀ i ∈ vertices, w ≠ output i) :
    retainedRoutePerm source output vertices w = w := by
  induction vertices with
  | nil => rfl
  | cons i is ih =>
    rw [retainedRoutePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hSrc i (by simp)) (hOut i (by simp))]
    exact ih (fun j hj => hSrc j (List.mem_cons_of_mem _ hj)) (fun j hj => hOut j (List.mem_cons_of_mem _ hj))

include disjoint in
theorem retainedRoutePerm_source (vertices : List I) (unique : vertices.Nodup) (i : I) (hi : i ∈ vertices) :
    retainedRoutePerm source output vertices (source i) = output i := by
  induction vertices with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [retainedRoutePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      apply retainedRoutePerm_off
      · exact fun k _ h => disjoint k i h.symm
      · exact fun k hk h => hj ((output.injective h) ▸ hk)
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [retainedRoutePerm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h => hij (source.injective h)) (disjoint i j)]
      exact ih hjs hi

include disjoint in
theorem retainedRoutePerm_output (vertices : List I) (unique : vertices.Nodup) (i : I) (hi : i ∈ vertices) :
    retainedRoutePerm source output vertices (output i) = source i := by
  induction vertices with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [retainedRoutePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      apply retainedRoutePerm_off
      · exact fun k hk h => hj ((source.injective h) ▸ hk)
      · exact fun k _ => disjoint i k
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [retainedRoutePerm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (disjoint j i).symm (fun h => hij (output.injective h))]
      exact ih hjs hi

/-- Appending the retained computation routing preserves the entire raw
readout law on any report wires that avoid both ends of every swap. -/
theorem retainedRouteWord_report_mass (vertices : List I) (readout : List (Fin n)) (event : Str → Bool)
    (hSrc : ∀ w ∈ readout, ∀ i ∈ vertices, w ≠ source i)
    (hOut : ∀ w ∈ readout, ∀ i ∈ vertices, w ≠ output i)
    (ψ : QState n) :
    (∑ a : Qubits readout.length, if event (List.ofFn a) then
      bornWeight (project readout a (runLayer (retainedRouteWord source output disjoint vertices) ψ)) else 0) =
      ∑ a : Qubits readout.length, if event (List.ofFn a) then bornWeight (project readout a ψ) else 0 := by
  rw [project_summed_reports, project_summed_reports, retainedRouteWord_run]
  let perm := retainedRoutePerm source output vertices
  let e : Qubits n ≃ Qubits n := Equiv.arrowCongr perm.symm (Equiv.refl Bool)
  have hReport (x : Qubits n) : readout.map (e x) = readout.map x := by
    apply List.map_congr_left
    intro w hw
    change x (perm w) = x w
    rw [retainedRoutePerm_off source output vertices w (hSrc w hw) (hOut w hw)]
  calc
    _ = ∑ x : Qubits n, if event (readout.map (e x)) then ‖ψ (e x)‖ ^ 2 else 0 := by
      simp only [hReport]
      rfl
    _ = _ := e.sum_comp (fun x => if event (readout.map x) then ‖ψ x‖ ^ 2 else 0)

end Routing

section TagRound

variable {r : ℕ} [NeZero r] {N n : ℕ}

/-- Only coordinate zero of each kept bank is routed. The other eight
coordinates remain the two endpoints of their original Bell tests. -/
def rspRetainedComputationPorts (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N) :
    RSPTagVertex r ↪ Fin n where
  toFun v := bank (keep v, 0)
  inj' _ _ h := keep.injective (congrArg Prod.fst (bank.injective h))

def rspChronologicalVertices (r : ℕ) [NeZero r] : List (RSPTagVertex r) :=
  (List.finRange (r * r)).map (rspTagVertexOrder r).symm

theorem rspChronologicalVertices_nodup (r : ℕ) [NeZero r] : (rspChronologicalVertices r).Nodup :=
  (List.nodup_finRange _).map (rspTagVertexOrder r).symm.injective

/-- Measure native Bell tags and place the surviving computation qubits
into their fixed public vertex register. The reported words are just the
original tag words. -/
def rspTagRoutedStep (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v) : RoundStep n :=
  let tag := rspTagNativeStep r (rspTagIncidenceWire r bank keep)
  let source := rspRetainedComputationPorts bank keep
  let route := retainedRouteWord source output (fun i j => hOutput (keep i, 0) j) (rspChronologicalVertices r)
  ⟨tag.inW, tag.circ ++ singletonLayers [route], tag.outW⟩

/-- The whole routed step has the same physical report distribution as the
original tag round, for every incoming state. -/
theorem rspTagRoutedStep_effect (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (message : Str) (event : Str → Bool) (ψ : QState n) :
    (IndependentEnsembleHybrid.quad (nativeRoundEffect (rspTagRoutedStep bank keep output hOutput) message event) ψ).re =
      (IndependentEnsembleHybrid.quad
        (nativeRoundEffect (rspTagNativeStep r (rspTagIncidenceWire r bank keep)) message event) ψ).re := by
  let tag := rspTagNativeStep r (rspTagIncidenceWire r bank keep)
  let source := rspRetainedComputationPorts bank keep
  let vertices := rspChronologicalVertices r
  have hSrc (w : Fin n) (hw : w ∈ tag.outW) (v : RSPTagVertex r) (_ : v ∈ vertices) : w ≠ source v := by
    change w ∈ List.ofFn ((rspTagIncidenceWire r bank keep) ∘ (rspTagReportOrder r).symm) at hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    let p := rspTagPort r ((rspTagReportOrder r).symm i)
    intro h
    have he : bank (keep p.1, p.2.succ) = bank (keep v, 0) := h
    exact Fin.succ_ne_zero _ (congrArg Prod.snd (bank.injective he))
  have hOut (w : Fin n) (hw : w ∈ tag.outW) (v : RSPTagVertex r) (_ : v ∈ vertices) : w ≠ output v := by
    change w ∈ List.ofFn ((rspTagIncidenceWire r bank keep) ∘ (rspTagReportOrder r).symm) at hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    let p := rspTagPort r ((rspTagReportOrder r).symm i)
    exact hOutput (keep p.1, p.2.succ) v
  let ζ := runLayered tag.circ (loadX tag.inW (padEnc message) ψ)
  let route := retainedRouteWord source output (fun i j => hOutput (keep i, 0) j) vertices
  have hRun : runLayered (rspTagRoutedStep bank keep output hOutput).circ
      (loadX (rspTagRoutedStep bank keep output hOutput).inW (padEnc message) ψ) = runLayer route ζ := by
    change runLayered (tag.circ ++ singletonLayers [route]) (loadX tag.inW (padEnc message) ψ) = _
    rw [show runLayered (tag.circ ++ singletonLayers [route]) (loadX tag.inW (padEnc message) ψ) =
      runLayered (singletonLayers [route]) ζ from List.foldl_append .., singletonLayers_run]
    simp [runLayered, ζ]
  rw [nativeRoundEffect_evaluate, nativeRoundEffect_evaluate, hRun]
  exact retainedRouteWord_report_mass source output _ vertices tag.outW event hSrc hOut ζ

/-- The final amplitudes are the Bell output with precisely the retained
computation coordinates placed at their corresponding output vertices. -/
theorem rspTagRoutedStep_run (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v) (ψ : QState n) :
    let source := rspRetainedComputationPorts bank keep
    let vertices := rspChronologicalVertices r
    let perm := retainedRoutePerm source output vertices
    runLayered (rspTagRoutedStep bank keep output hOutput).circ ψ =
        permuteCircuitState perm (runLayered (rspTagNativeStep r (rspTagIncidenceWire r bank keep)).circ ψ) ∧
      (∀ v, perm (source v) = output v) ∧ (∀ v, perm (output v) = source v) := by
  let tag := rspTagNativeStep r (rspTagIncidenceWire r bank keep)
  let source := rspRetainedComputationPorts bank keep
  let vertices := rspChronologicalVertices r
  let apart (i j : RSPTagVertex r) : source i ≠ output j := hOutput (keep i, 0) j
  let route := retainedRouteWord source output apart vertices
  let perm := retainedRoutePerm source output vertices
  let ζ := runLayered tag.circ ψ
  have hVertex (v : RSPTagVertex r) : v ∈ vertices :=
    List.mem_map.mpr ⟨rspTagVertexOrder r v, List.mem_finRange _, (rspTagVertexOrder r).symm_apply_apply v⟩
  have hRun : runLayered (rspTagRoutedStep bank keep output hOutput).circ ψ = runLayer route ζ := by
    change runLayered (tag.circ ++ singletonLayers [route]) ψ = _
    rw [show runLayered (tag.circ ++ singletonLayers [route]) ψ =
      runLayered (singletonLayers [route]) ζ from List.foldl_append .., singletonLayers_run]
    simp [runLayered, ζ]
  exact ⟨hRun.trans (retainedRouteWord_run source output apart vertices ζ),
    fun v => retainedRoutePerm_source source output apart vertices (rspChronologicalVertices_nodup r) v (hVertex v),
    fun v => retainedRoutePerm_output source output apart vertices (rspChronologicalVertices_nodup r) v (hVertex v)⟩

end TagRound

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedRoutingCompiler


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeProgramEncoding NativeEvalProgram
open HonestSourceEval UnaryTupleArithmetic

private def cvqcPrivate8_rspRouteHeader (stride base width targetBase : ℕ) (ids : List ℕ) : Str :=
  tup [unary stride, unary base, unary width, unary targetBase, tup (ids.map unary)]

private def cvqcPrivate8_routeRowBytes (width source target : ℕ) : Str :=
  gateBytes width 4 source target ++ gateBytes width 4 target source ++ gateBytes width 4 source target

/-- The tape machine emits one SWAP as three native directed CNOT records,
using the literal indexed attempt field and the affine public output index. -/
theorem rspRetainedRouteRow_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (stride base width targetBase : ℕ) (ids : List ℕ) (i : ℕ) (hi : i < ids.length),
        f (tup [cvqcPrivate8_rspRouteHeader stride base width targetBase ids, unary i]) =
          cvqcPrivate8_routeRowBytes width (stride * ids[i]'hi + base) (targetBase + i) := by
  obtain ⟨lookup, hLookup, hL⟩ := attemptField_polytime
  obtain ⟨bytes, hBytes, hB⟩ := gateBytes_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hf using (fun j : Fin 5 => tupField_polytime j)
  let header := pair 0
  let index := pair 1
  let stride := field 0 ∘ header
  let base := field 1 ∘ header
  let width := field 2 ∘ header
  let targetBase := field 3 ∘ header
  let ids := field 4 ∘ header
  let attempt (s : Str) := lookup (tup [index s, ids s])
  have hAttempt : PolyTimeComputable attempt := hLookup.comp ((hPair 1).tup2 ((hField 4).comp (hPair 0)))
  obtain ⟨affine, hAffine, hA⟩ : HasProgram (fun a : Fin 3 → ℕ => a 0 * a 1 + a 2) :=
    add (mul (argument 0) (argument 1)) (argument 2)
  obtain ⟨plus, hPlus, hP⟩ : HasProgram (fun a : Fin 2 → ℕ => a 0 + a 1) :=
    add (argument 0) (argument 1)
  let args := fun s => tup [stride s, attempt s, base s]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [stride, attempt, base]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (hField 0).comp (hPair 0)
    · exact hAttempt
    · exact (hField 1).comp (hPair 0)
  let src := affine ∘ args
  let dst := plus ∘ (fun s => tup [targetBase s, index s])
  have hFrom : PolyTimeComputable src := hAffine.comp hArgs
  have hTo : PolyTimeComputable dst := hPlus.comp (((hField 3).comp (hPair 0)).tup2 (hPair 1))
  let op := StringTransducers.rewriteBits (unary 4) [] (fun _ => [])
  have hOp : PolyTimeComputable op := StringTransducers.rewriteBits_polytime ..
  let cnot (source target : Str → Str) (s : Str) := bytes (tup [width s, tup [op s, source s, target s]])
  have hCnot (source target : Str → Str) (hSrc : PolyTimeComputable source) (hTgt : PolyTimeComputable target) :
      PolyTimeComputable (cnot source target) := by
    have hRec : PolyTimeComputable (fun s => tup [op s, source s, target s]) := by
      apply tuple_polytime [op, source, target]
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hOp
      · exact hSrc
      · exact hTgt
    exact hBytes.comp (((hField 2).comp (hPair 0)).tup2 hRec)
  refine ⟨fun s => cnot src dst s ++ cnot dst src s ++ cnot src dst s,
    ((hCnot src dst hFrom hTo).append (hCnot dst src hTo hFrom)).append (hCnot src dst hFrom hTo), ?_⟩
  intro s b w t rows i hi
  let x := tup [cvqcPrivate8_rspRouteHeader s b w t rows, unary i]
  have hHead : header x = cvqcPrivate8_rspRouteHeader s b w t rows := hp _
    ![cvqcPrivate8_rspRouteHeader s b w t rows, unary i]
  have hIndex : index x = unary i := hp _ ![cvqcPrivate8_rspRouteHeader s b w t rows, unary i]
  have hField' (j : Fin 5) : field j (header x) =
      (![unary s, unary b, unary w, unary t, tup (rows.map unary)] : Fin 5 → Str) j := by
    rw [hHead]
    exact hf j ![unary s, unary b, unary w, unary t, tup (rows.map unary)]
  have hSource : src x = unary (s * rows[i]'hi + b) := by
    have hVal : attempt x = unary (rows[i]'hi) := by
      unfold attempt ids
      rw [hIndex, Function.comp_apply, hField' 4]
      exact hL i rows hi
    change affine (tup [field 0 (header x), attempt x, field 1 (header x)]) = _
    rw [hField' 0, hField' 1, hVal]
    exact hA ![s, rows[i]'hi, b]
  have hTarget : dst x = unary (t + i) := by
    change plus (tup [field 3 (header x), index x]) = _
    rw [hField' 3, hIndex]
    exact hP ![t, i]
  have hWidth : width x = unary w := hField' 2
  have hOpcode : op x = unary 4 := by simp [op, StringTransducers.rewriteBits]
  change cnot src dst x ++ cnot dst src x ++ cnot src dst x = _
  unfold cnot cvqcPrivate8_routeRowBytes
  rw [hSource, hTarget, hWidth, hOpcode]
  let left := s * rows[i]'hi + b
  let right := t + i
  change bytes (tup [unary w, SourceGateRecords.record 4 left right]) ++
    bytes (tup [unary w, SourceGateRecords.record 4 right left]) ++
      bytes (tup [unary w, SourceGateRecords.record 4 left right]) = _
  have hLR := hB w 4 left right
  have hRL := hB w 4 right left
  change bytes (tup [unary w, SourceGateRecords.record 4 left right]) = _ at hLR
  change bytes (tup [unary w, SourceGateRecords.record 4 right left]) = _ at hRL
  rw [hLR, hRL]

private theorem cvqcPrivate8_native_embed_refl {n : ℕ} (g : Instr n) : Steane.embedInstr (Fin.castLEEmb le_rfl) g = g := by
  cases g <;> rfl

private theorem cvqcPrivate8_gateProgram_record_stream {n : ℕ} (word : List (Instr n)) :
    gateProgram word word.length = word.flatMap (fun g => List.ofFn (NativeProgramCode.record (some g))) := by
  rw [gateProgram_eq _ _ le_rfl, Nat.sub_self]
  simp [RepeatEmitter.repeatPayload]

private theorem cvqcPrivate8_gateProgram_exact_append {n : ℕ} (gates route : List (Instr n)) :
    gateProgram (gates ++ route) (gates.length + route.length) =
      gateProgram gates gates.length ++ gateProgram route route.length := by
  rw [← List.length_append, cvqcPrivate8_gateProgram_record_stream, cvqcPrivate8_gateProgram_record_stream, cvqcPrivate8_gateProgram_record_stream,
    List.flatMap_append]

theorem retainedRouteWord_length {I : Type} {n : ℕ} (source output : I ↪ Fin n)
    (hOut : ∀ i j, source i ≠ output j) (xs : List I) :
    (retainedRouteWord source output hOut xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change ((brickworkSwap (source i) (output i) (hOut i i)) ++ retainedRouteWord source output hOut is).length = _
    rw [List.length_append, ih]
    simp only [brickworkSwap, List.length_cons, List.length_nil]
    omega

private theorem cvqcPrivate8_routedRow_bytes {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    (brickworkSwap a b h).flatMap (fun g => List.ofFn (NativeProgramCode.record (some g))) =
      cvqcPrivate8_routeRowBytes n a.val b.val := by
  have hCnot (i j : Fin n) (hij : i ≠ j) :
      List.ofFn (NativeProgramCode.record (some (.cnot i j hij))) = gateBytes n 4 i.val j.val := by
    simpa only [cvqcPrivate8_native_embed_refl] using gate_code (Nat.le_refl n) (.cnot i j hij)
  simp only [brickworkSwap, List.flatMap_cons, List.flatMap_nil, List.append_nil, hCnot, cvqcPrivate8_routeRowBytes, List.append_assoc]

/-- Emit the exact contiguous added native gate bank in chronological
order. The target layout is a consecutive public block of vertices. -/
theorem rspRetainedRouteRows_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (r : ℕ) [NeZero r] (stride base width targetBase : ℕ) (ids : List ℕ) (hKeep : r * r ≤ ids.length)
        (source output : RSPTagVertex r ↪ Fin width) (hOut : ∀ i j, source i ≠ output j),
        (∀ v, (source v).val = stride * ids[(rspTagVertexOrder r v).val]'((rspTagVertexOrder r v).isLt.trans_le hKeep) + base) →
        (∀ v, (output v).val = targetBase + (rspTagVertexOrder r v).val) →
        f (tup [cvqcPrivate8_rspRouteHeader stride base width targetBase ids, unary (r * r)]) =
          gateProgram (retainedRouteWord source output hOut (rspChronologicalVertices r)) (3 * (r * r)) := by
  obtain ⟨row, hRow, hR⟩ := rspRetainedRouteRow_polytime
  obtain ⟨emit, hEmit, hE⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨emit, hEmit, ?_⟩
  intro r _ stride base width targetBase ids hKeep source output hOut hSrc hTgt
  let w := cvqcPrivate8_rspRouteHeader stride base width targetBase ids
  let swapped := retainedRouteWord source output hOut (rspChronologicalVertices r)
  have hLen : swapped.length = 3 * (r * r) := by
    rw [retainedRouteWord_length]
    simp only [rspChronologicalVertices, List.length_map, List.length_finRange]
  change emit (tup [w, unary (r * r)]) = gateProgram swapped (3 * (r * r))
  rw [← hLen, cvqcPrivate8_gateProgram_record_stream, hE, ← TicketRows.finRange_values]
  simp only [swapped, retainedRouteWord, rspChronologicalVertices, List.flatMap_map, List.flatMap_assoc]
  apply congrArg (fun fn => (List.finRange (r * r)).flatMap fn)
  funext i
  let v := (rspTagVertexOrder r).symm i
  have hIdx : rspTagVertexOrder r v = i := (rspTagVertexOrder r).apply_symm_apply i
  have hFrom := hSrc v
  have hTo := hTgt v
  rw [hIdx] at hFrom hTo
  rw [hR stride base width targetBase ids i.val (i.isLt.trans_le hKeep), cvqcPrivate8_routedRow_bytes]
  change cvqcPrivate8_routeRowBytes width _ _ = cvqcPrivate8_routeRowBytes width (source v).val (output v).val
  rw [hFrom, hTo]


/-- Routed geometry with the literal two-field retained-attempt packet. -/
def rspRoutedTagCompilerInput (r stride base width targetBase : ℕ) (message : Str) : Str :=
  tup [unary r, unary stride, unary base, unary width, unary targetBase, message]

/-- The native Eval description of the tag circuit and the appended route. -/
def rspRoutedTagEval {r : ℕ} [NeZero r] {N n : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (out : RSPTagVertex r ↪ Fin n) (hOut : ∀ p v, bank p ≠ out v) : EvalCircuit :=
  let E := rspTagRoutedStep bank keep out hOut
  ⟨n, E.circ, E.outW⟩

private theorem cvqcPrivate8_flatten_route_layers {n : ℕ} (word : List (Instr n)) :
    (singletonLayers [word]).flatten = word := by
  change ((word ++ []).map fun g => [g]).flatten = word
  simp only [List.append_nil]
  induction word with
  | nil => rfl
  | cons g gs ih => simp [ih]

private theorem cvqcPrivate8_actual_route_gates {r : ℕ} [NeZero r] {N n : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (out : RSPTagVertex r ↪ Fin n) (hOut : ∀ p v, bank p ≠ out v) :
    let ports := rspTagIncidenceWire r bank keep
    let route := retainedRouteWord (rspRetainedComputationPorts bank keep) out
      (fun i j => hOut (keep i, 0) j) (rspChronologicalVertices r)
    gateProgram (evalWord (rspRoutedTagEval bank keep out hOut) (by exact le_rfl)) (8 * r ^ 2 + 3 * (r * r)) =
      gateProgram (evalWord (rspTagEval r n ports) (by exact le_rfl)) (8 * r ^ 2) ++ gateProgram route (3 * (r * r)) := by
  let ports := rspTagIncidenceWire r bank keep
  let bell : List (Instr n) := (rspTagEval r n ports).circ.flatten
  let src := rspRetainedComputationPorts bank keep
  let apart (i j : RSPTagVertex r) : src i ≠ out j := hOut (keep i, 0) j
  let route := retainedRouteWord src out apart (rspChronologicalVertices r)
  let layers : Layered n := (rspRoutedTagEval bank keep out hOut).circ
  let word : List (Instr n) := evalWord (rspRoutedTagEval bank keep out hOut) (by exact Nat.le_refl n)
  have hBell : bell.length = 8 * r ^ 2 := rspTagEval_gateLength ports
  have hRoute : route.length = 3 * (r * r) := (retainedRouteWord_length src out apart _).trans (by
    simp only [rspChronologicalVertices, List.length_map, List.length_finRange]
    )
  have hMap (xs : List (Instr n)) : xs.map (Steane.embedInstr (Fin.castLEEmb le_rfl)) = xs := by
    rw [show Steane.embedInstr (Fin.castLEEmb (by exact le_rfl : n ≤ n)) = id from funext cvqcPrivate8_native_embed_refl, List.map_id]
  have hWord : word = bell ++ route := by
    change layers.flatten.map (Steane.embedInstr (Fin.castLEEmb le_rfl)) = _
    rw [hMap layers.flatten]
    change ((rspTagNativeStep r ports).circ ++ singletonLayers [route]).flatten = bell ++ route
    rw [List.flatten_append, cvqcPrivate8_flatten_route_layers]
    rfl
  change gateProgram word (8 * r ^ 2 + 3 * (r * r)) =
    gateProgram (List.map (Steane.embedInstr (Fin.castLEEmb le_rfl)) bell) (8 * r ^ 2) ++ gateProgram route (3 * (r * r))
  rw [hWord, hMap, ← hBell, ← hRoute, cvqcPrivate8_gateProgram_exact_append]

/-- Assemble exact Bell and routing gate banks and the original Bell report
bank, without inspecting encrypted report contents. -/
theorem rspRoutedTagRawProgram_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (r : ℕ) [NeZero r] (stride base width targetBase N : ℕ) (ids : List ℕ) (hKeep : r * r ≤ ids.length)
        (bank : (Fin N × Fin 9) ↪ Fin width) (keep : RSPTagVertex r ↪ Fin N)
        (output : RSPTagVertex r ↪ Fin width) (hOut : ∀ p v, bank p ≠ output v),
        (∀ v, (keep v).val = ids[(rspTagVertexOrder r v).val]'((rspTagVertexOrder r v).isLt.trans_le hKeep)) →
        (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
        (∀ v, (output v).val = targetBase + (rspTagVertexOrder r v).val) →
        f (rspRoutedTagCompilerInput r stride base width targetBase (tup [unary r, tup (ids.map unary)])) =
          rawEvalProgram width (8 * r ^ 2 + 3 * (r * r)) (8 * r ^ 2) (rspRoutedTagEval bank keep output hOut)
            (by exact le_rfl) := by
  obtain ⟨bell, hBell, hB⟩ := tagProgram_polytime
  obtain ⟨blocks, hBlocks, hBl⟩ := evalProgram_polytime
  obtain ⟨route, hRoute, hR⟩ := rspRetainedRouteRows_polytime
  choose field hField hf using (fun i : Fin 6 => tupField_polytime i)
  choose pair hPair hp using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨count, hCount, hC⟩ : HasProgram (fun a : Fin 1 → ℕ => a 0 * a 0) := mul (argument 0) (argument 0)
  obtain ⟨bellCount, hBellCount, hBC⟩ : HasProgram (fun a : Fin 1 → ℕ => 8 * (a 0 * a 0)) :=
    mul (constant 8) (mul (argument 0) (argument 0))
  let side := fun x => tup [field 0 x]
  have hSide : PolyTimeComputable side :=
    by simpa [side, tup, Function.comp_def] using (StringTransducers.selfDelim_polytime.comp (hField 0))
  let vertices := count ∘ side
  let slots := bellCount ∘ side
  let oldInput := fun x => tup [field 0 x, field 1 x, field 2 x, field 3 x, field 5 x]
  have hOldInput : PolyTimeComputable oldInput := by
    apply tuple_polytime [field 0, field 1, field 2, field 3, field 5]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact hField _
  let buildInput := fun x => tup [field 3 x, slots x, slots x, bell (oldInput x)]
  have hBuildInput : PolyTimeComputable buildInput := by
    apply tuple_polytime [field 3, slots, slots, bell ∘ oldInput]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 3
    · exact hBellCount.comp hSide
    · exact hBellCount.comp hSide
    · exact hBell.comp hOldInput
  let routes := fun x => tup [field 1 x, field 2 x, field 3 x, field 4 x, pair 1 (field 5 x)]
  have hRoutes : PolyTimeComputable routes := by
    apply tuple_polytime [field 1, field 2, field 3, field 4, pair 1 ∘ field 5]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact (hPair 1).comp (hField 5)
  let swaps := fun x => route (tup [routes x, vertices x])
  have hSwaps : PolyTimeComputable swaps := hRoute.comp (hRoutes.tup2 (hCount.comp hSide))
  let old := blocks ∘ buildInput
  have hOld : PolyTimeComputable old := hBlocks.comp hBuildInput
  refine ⟨fun x => pair 0 (old x) ++ swaps x ++ pair 1 (old x),
    (((hPair 0).comp hOld).append hSwaps).append ((hPair 1).comp hOld), ?_⟩
  intro r _ stride base width targetBase N ids hKeep bank keep output hOut hKeepIndex hBank hOutput
  let tape := tup [unary r, tup (ids.map unary)]
  let w := rspRoutedTagCompilerInput r stride base width targetBase tape
  let ports := rspTagIncidenceWire r bank keep
  let E := rspTagEval r width ports
  let source := rspRetainedComputationPorts bank keep
  let disjoint (i j : RSPTagVertex r) : source i ≠ output j := hOut (keep i, 0) j
  let word := retainedRouteWord source output disjoint (rspChronologicalVertices r)
  let h := Nat.le_refl width
  let K := r * r
  let tagSlots := 8 * r ^ 2
  have hF (i : Fin 6) : field i w = (![unary r, unary stride, unary base, unary width, unary targetBase, tape] : Fin 6 → Str) i :=
    hf i ![unary r, unary stride, unary base, unary width, unary targetBase, tape]
  have hK : vertices w = unary K := by
    change count (tup [field 0 w]) = _
    rw [hF 0]
    exact hC (fun _ => r)
  have hS : slots w = unary tagSlots := by
    change bellCount (tup [field 0 w]) = _
    rw [hF 0]
    change bellCount (input (fun _ : Fin 1 => r)) = _
    simpa only [tagSlots, pow_two] using hBC (fun _ => r)
  have hPorts (e : RSPTagEdge r) (b : Bool) : (ports (e, b)).val = tagWireOrdinal r stride base ids e b := by
    let p := rspTagPort r (e, b)
    change (bank (keep p.1, p.2.succ)).val = _
    rw [hBank, hKeepIndex]
    have hGet : ids.getD (rspTagVertexOrder r p.1).val 0 =
        ids[(rspTagVertexOrder r p.1).val]'((rspTagVertexOrder r p.1).isLt.trans_le hKeep) :=
      List.getD_eq_getElem _ _ _
    change _ = stride * ids.getD (rspTagVertexOrder r p.1).val 0 + base + (p.2.val + 1)
    rw [hGet]
    rfl
  have hBellLen : E.circ.flatten.length = tagSlots := rspTagEval_gateLength ports
  have hReportLen : E.outW.length = tagSlots := rspTagNativeStep_report_length r ports
  have hBuild : buildInput w = tup [unary width, unary tagSlots, unary tagSlots, E.encode] := by
    have hOld : oldInput w = tagRuntimeInput r stride base width tape := by
      unfold oldInput
      rw [hF 0, hF 1, hF 2, hF 3, hF 5]
      rfl
    unfold buildInput
    rw [hF 3, hS, hOld, hB r stride base width ids hKeep ports hPorts]
    rfl
  have hTagOut : old w = evalProgram width tagSlots tagSlots E h := by
    change blocks (buildInput w) = _
    rw [hBuild, hBl width tagSlots tagSlots E h hBellLen.le hReportLen.le]
  have hSwapOut : swaps w = gateProgram word (3 * K) := by
    have hRouteHeader : routes w = cvqcPrivate8_rspRouteHeader stride base width targetBase ids := by
      unfold routes
      rw [hF 1, hF 2, hF 3, hF 4, hF 5]
      have hIds : pair 1 tape = tup (ids.map unary) := hp 1 ![unary r, tup (ids.map unary)]
      exact congrArg (fun field => tup [unary stride, unary base, unary width, unary targetBase, field]) hIds
    unfold swaps
    rw [hRouteHeader, hK]
    apply hR r stride base width targetBase ids hKeep source output disjoint _ hOutput
    intro v
    change (bank (keep v, 0)).val = _
    rw [hBank, hKeepIndex, Fin.val_zero, Nat.add_zero]
  let gate := gateProgram (evalWord E h) tagSlots
  let report := readoutProgram (E.outW.map (Fin.castLEEmb h)) tagSlots
  have hOldP : old w = tup (List.ofFn (![gate, report] : Fin 2 → Str)) := hTagOut
  change pair 0 (old w) ++ swaps w ++ pair 1 (old w) = _
  rw [hOldP, hp 0, hp 1, hSwapOut]
  change gate ++ gateProgram word (3 * K) ++ report =
    gateProgram (evalWord (rspRoutedTagEval bank keep output hOut) h) (tagSlots + 3 * K) ++ report
  exact congrArg (fun gates : Str => gates ++ report) (cvqcPrivate8_actual_route_gates bank keep output hOut).symm

/-- The routed compiler consumes the actual verifier packet, with its retained
addresses taken directly from the original private chronological log. -/
theorem rspRoutedTagRawProgram_log_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (r : ℕ) [NeZero r] (stride base width targetBase : ℕ) (log : RSPAttemptLog)
        (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
        (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
        (bank : (Fin log.attempts × Fin 9) ↪ Fin width)
        (output : RSPTagVertex r ↪ Fin width) (hOut : ∀ p v, bank p ≠ output v),
        (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
        (∀ v, (output v).val = targetBase + (rspTagVertexOrder r v).val) →
        let keep := rspTagChosenAttempts r log hKeep hb hn
        f (rspRoutedTagCompilerInput r stride base width targetBase (rspVerifierTagMessage r log)) =
          rawEvalProgram width (8 * r ^ 2 + 3 * (r * r)) (8 * r ^ 2) (rspRoutedTagEval bank keep output hOut)
            (by exact le_rfl) := by
  obtain ⟨f, hf, hF⟩ := rspRoutedTagRawProgram_polytime
  refine ⟨f, hf, ?_⟩
  intro r _ stride base width targetBase log hk hb hn bank output hOut hBank hTarget
  let ids := log.retained.reverse.map RSPRetainedPreparation.attempt
  let keep := rspTagChosenAttempts r log hk hb hn
  have hLen : r * r ≤ ids.length := by simpa only [ids, List.length_map, List.length_reverse] using hk
  have hIdx (v : RSPTagVertex r) : (keep v).val =
      ids[(rspTagVertexOrder r v).val]'((rspTagVertexOrder r v).isLt.trans_le hLen) := by
    change (keptAtTagVertex r log hk v).attempt =
      (log.retained.reverse.map RSPRetainedPreparation.attempt)[(rspTagVertexOrder r v).val]
    rw [List.getElem_map]
    rfl
  have hMessage : rspVerifierTagMessage r log = tup [unary r, tup (ids.map unary)] := by
    simp only [rspVerifierTagMessage, ids, List.map_map, Function.comp_def]
  dsimp only
  rw [hMessage]
  exact hF r stride base width targetBase log.attempts ids hLen bank keep output hOut hIdx hBank hTarget

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestSchedule


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeRoundSerializer
open BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The source's round pair and nine retained coordinates within its bank.
The final Bell interpreter uses all the source banks as its ordered data. -/
structure HonestRSPSchedule (r : ℕ) where
  tag : TagRoundBounds r
  attempts : ℕ
  attempt : Prover
  reference : Fin 9 ↪ Fin attempt.n
  twoRounds : attempt.steps.length = 2
  attemptFits : attempt.n ≤ tag.stride
  referenceOffset : ∀ j, (reference j).val = tag.base + j.val
  bankFits : tag.base + 9 ≤ tag.stride
  dataFits : attempts * tag.stride ≤ tag.pipeline.data

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

/-- The tag compiler occupies the prefix of the total register. -/
def HonestRSPSchedule.attemptOffset (i : ℕ) : ℕ :=
  d.tag.pipeline.compilerWidth A + d.tag.stride * i

private theorem HonestRSPSchedule.cvqcPrivate9_attemptWithin (i : Fin d.attempts) :
    d.tag.stride * i.val + d.attempt.n ≤ d.tag.pipeline.data := by
  have hi := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ, Nat.mul_comm d.tag.stride d.attempts] at hi
  have hData := d.dataFits
  have hAttempt := d.attemptFits
  omega

theorem HonestRSPSchedule.attemptAmbient (i : Fin d.attempts) :
    d.attemptOffset A i.val + d.attempt.n ≤ d.tag.width A := by
  have hi := d.cvqcPrivate9_attemptWithin i
  have hWidth : d.tag.pipeline.data ≤ d.tag.pipeline.evalWidth := by
    change d.tag.pipeline.data ≤ NativeEvalProgram.width d.tag.pipeline.data d.tag.pipeline.gates d.tag.pipeline.reports
    unfold NativeEvalProgram.width NativeProgramCode.width NativeProgramInterpreter.width
    omega
  have h := Nat.add_le_add_left (hi.trans hWidth) (d.tag.pipeline.compilerWidth A)
  simpa only [HonestRSPSchedule.attemptOffset, Nat.add_assoc] using h

/-- The exact common-register placement of a source attempt. -/
def HonestRSPSchedule.attemptWire (i : Fin d.attempts) : Fin d.attempt.n ↪ Fin (d.tag.width A) :=
  wireOffset (d.attemptOffset A i.val) (d.attemptAmbient A i)

theorem HonestRSPSchedule.attemptWire_disjoint (i j : Fin d.attempts) (h : i ≠ j)
    (a b : Fin d.attempt.n) : d.attemptWire A i a ≠ d.attemptWire A j b := by
  intro he
  have hv := congrArg Fin.val he
  change d.tag.pipeline.compilerWidth A + d.tag.stride * i.val + a.val =
    d.tag.pipeline.compilerWidth A + d.tag.stride * j.val + b.val at hv
  have ha := a.isLt
  have hb := b.isLt
  have hf := d.attemptFits
  have hne : i.val ≠ j.val := fun hn => h (Fin.ext hn)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hs
    omega
  · have hs := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ] at hs
    omega

/-- The Bell interpreter's ordered attempt array is exactly the array of
source reference wires, including nonzero offsets inside each attempt. -/
theorem HonestRSPSchedule.attemptWire_reference (i : Fin d.attempts) (j : Fin 9) :
    d.attemptWire A i (d.reference j) =
      dataWire (d.tag.pipeline.layout A) (d.tag.attemptBank d.attempts d.bankFits d.dataFits (i, j)) := by
  apply Fin.ext
  change d.tag.pipeline.compilerWidth A + d.tag.stride * i.val + (d.reference j).val =
    d.tag.pipeline.compilerWidth A + (d.tag.stride * i.val + d.tag.base + j.val)
  rw [d.referenceOffset]
  omega

theorem HonestRSPSchedule.attemptWire_in_data (i : Fin d.attempts) (j : Fin d.attempt.n) :
    ∃ k : Fin d.tag.pipeline.data, dataWire (d.tag.pipeline.layout A) k = d.attemptWire A i j := by
  refine ⟨⟨d.tag.stride * i.val + j.val, ?_⟩, ?_⟩
  · have hj := j.isLt
    have h := d.cvqcPrivate9_attemptWithin i
    omega
  · apply Fin.ext
    change d.tag.pipeline.compilerWidth A + (d.tag.stride * i.val + j.val) =
      d.tag.pipeline.compilerWidth A + d.tag.stride * i.val + j.val
    exact (Nat.add_assoc ..).symm

/-- Run each encrypted source attempt in its own fresh bank, then run exactly
one compiler-driven Bell round over all retained banks. -/
def HonestRSPSchedule.sourceSteps : List (RoundStep (d.tag.width A)) :=
  (List.finRange d.attempts).flatMap (fun i => d.attempt.steps.map
    (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i)))

def HonestRSPSchedule.prover : Prover :=
  ⟨d.tag.width A, d.sourceSteps A ++ [d.tag.step A]⟩

theorem HonestRSPSchedule.sourceSteps_length : (d.sourceSteps A).length = 2 * d.attempts := by
  have h (l : List (Fin d.attempts)) :
      (l.flatMap (fun i => d.attempt.steps.map
        (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i)))).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, d.twoRounds, ih, List.length_cons]
      omega
  unfold HonestRSPSchedule.sourceSteps
  rw [h, List.length_finRange]

theorem HonestRSPSchedule.prover_valid (hAttempt : d.attempt.Valid) : (d.prover A).Valid := by
  intro step hStep
  change step ∈ d.sourceSteps A ++ [d.tag.step A] at hStep
  rcases List.mem_append.mp hStep with hs | ht
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
    obtain ⟨s, hSource, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hIn, hOut, _⟩ := hAttempt s hSource
    exact relocateStep_valid _ _ _ hIn hOut
  · obtain rfl := List.mem_singleton.mp ht
    exact d.tag.step_valid A

section NativeSource

variable (B : TM2ComputableAux Bool Bool) [∀ k, Fintype (B.tm.Γ k)]

/-- Instantiate the affine schedule with the checked two-round honest source,
sharing exactly its nine preparation coordinates with the Bell program. -/
def HonestRSPSchedule.fromSource (tag : TagRoundBounds r) (attempts : ℕ)
    (source : HonestSourceEval.RoundBounds) (capacity : ℕ) (hK : 11 ≤ source.source.k)
    (hStride : scheduleWidth B source capacity ≤ tag.stride)
    (hBase : tag.base = source.pipeline.width B)
    (hData : attempts * tag.stride ≤ tag.pipeline.data) : HonestRSPSchedule r where
  tag := tag
  attempts := attempts
  attempt := twoStepProver B source capacity hK
  reference := (Fin.castLEEmb (by decide : 9 ≤ 11)).trans (referenceBank B source capacity hK)
  twoRounds := rfl
  attemptFits := hStride
  referenceOffset j := by
    change source.pipeline.width B + j.val = tag.base + j.val
    rw [hBase]
  bankFits := by
    have h := hStride
    change source.pipeline.width B + source.source.k + secondCoreWidth capacity ≤ tag.stride at h
    rw [hBase]
    omega
  dataFits := hData

end NativeSource

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestScheduleSupport


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeRoundSerializer NativeProgramEncoding
open BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

/-- All wires of the final Bell interpreter outside its shared data register
are still zero on the support of a source-prefix path. -/
def HonestRSPSchedule.outsideDataZero (ψ : QState (d.tag.width A)) : Prop :=
  ∀ x, ψ x ≠ 0 → ∀ j, (¬ ∃ k, dataWire (d.tag.pipeline.layout A) k = j) → x j = false

private theorem cvqcPrivate10_zero_supported : d.outsideDataZero A (zeroState (d.tag.width A)) := by
  classical
  intro x hx j _
  by_contra h
  apply hx
  have hZero : x ≠ (fun _ => false) := fun he => h (congrFun he j)
  exact if_neg hZero

private theorem cvqcPrivate10_relocated_source_preserves {s : RoundStep (d.tag.width A)} (hs : s ∈ d.sourceSteps A)
    (msg : Str) (ψ : QState (d.tag.width A)) (h : d.outsideDataZero A ψ)
    (a : Qubits s.outW.length) : d.outsideDataZero A (NativeFixedTranscript.response (some s) msg ψ a) := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
  obtain ⟨step, _, rfl⟩ := List.mem_map.mp hi
  let moved := relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) step
  intro x hx j hj
  change project moved.outW a (runLayered moved.circ (loadX moved.inW (padEnc msg) ψ)) x ≠ 0 at hx
  unfold project at hx
  split at hx
  next _ =>
    by_contra hBad
    apply hx
    rw [relocateStep_response]
    have hOutside : ¬∃ k, d.attemptWire A i k = j := by
      rintro ⟨k, he⟩
      obtain ⟨l, hl⟩ := d.attemptWire_in_data A i k
      exact hj ⟨l, hl.trans he⟩
    have hZero : (fun y => ψ (Steane.replaceBits (d.attemptWire A i) x y)) = 0 := by
      funext y
      by_contra hn
      apply hBad
      have he := h _ hn j hj
      rwa [Steane.replaceBits_outside _ _ _ _ hOutside] at he
    change runLayered step.circ (loadX step.inW (padEnc msg)
      (fun y => ψ (Steane.replaceBits (d.attemptWire A i) x y))) (x ∘ d.attemptWire A i) = 0
    rw [hZero]
    exact congrFun (Steane.runLayered_zero step.circ) _
  next _ => exact (hx rfl).elim

/-- Arbitrary prefix replies, including zero-mass histories, leave the final
tag compiler and readout ancillas fresh. -/
theorem HonestRSPSchedule.path_outsideDataZero (messages : ℕ → Str) (i rounds : ℕ)
    (p : NativeFixedTranscript.Path (d.prover A) i rounds) (hCut : i + rounds ≤ 2 * d.attempts)
    (ψ : QState (d.tag.width A)) (h : d.outsideDataZero A ψ) :
    d.outsideDataZero A (NativeFixedTranscript.pathState (d.prover A) messages i rounds p ψ) := by
  induction rounds generalizing i ψ with
  | zero => exact h
  | succ rounds ih =>
    obtain ⟨a, tail⟩ := p
    have hBefore : i < (d.sourceSteps A).length := by rw [d.sourceSteps_length A]; omega
    have hStep : (d.prover A).steps[i]? = (d.sourceSteps A)[i]? := List.getElem?_append_left hBefore
    have hResponse : d.outsideDataZero A (NativeFixedTranscript.response (d.prover A).steps[i]?
        (messages i) ψ a) := by
      generalize hEq : (d.prover A).steps[i]? = step at a ⊢
      cases step with
      | none => exact h
      | some step =>
        exact cvqcPrivate10_relocated_source_preserves A d (List.mem_of_getElem? (hStep.symm.trans hEq)) _ _ h a
    exact ih (i + 1) tail (by omega) _ hResponse

private theorem cvqcPrivate10_clean_after_data {n slots bits : ℕ} (x : Qubits (NativeProgramInterpreter.width n slots bits))
    (h : ∀ i, n ≤ i.val → x i = false) : ¬NativeProgramInterpreter.dirty x := by
  have hZero := h (NativeProgramInterpreter.zeroWire n slots bits) (by
    change n ≤ n + slots * bits + bits + 3; omega)
  have hCarry (i : Fin (bits + 2)) := h (NativeProgramInterpreter.carryWire n slots bits i) (by
    change n ≤ n + slots * bits + 1 + i.val; omega)
  have hSelect := h (NativeProgramInterpreter.selectionWire n slots bits) (by
    change n ≤ n + slots * bits; omega)
  simp only [NativeProgramInterpreter.dirty, hZero, hCarry, hSelect, Bool.false_eq_true, false_or,
    exists_false, not_false_eq_true]

/-- Outside-data zero support supplies every clean register required by the
compiler-driven Eval round. -/
theorem _root_.QSampVerif.NativeEvalProgram.PipelineBounds.ready_of_outsideDataZero (p : PipelineBounds) (ψ : QState (p.width A))
    (hs : ∀ x, ψ x ≠ 0 → ∀ j, (¬∃ k, dataWire (p.layout A) k = j) → x j = false) :
    TagInterpreterReady (p.compilerWires A) (fun _ => false) ψ := by
  let L := p.layout A
  let W := p.compilerWires A
  intro x hx
  have hG (i : Fin (NativeProgramCode.width p.data p.gates)) (hi : p.data ≤ i.val) :
      x (L.program i) = false := by
    apply hs x hx
    rintro ⟨j, h⟩
    have he := congrArg Fin.val (L.program.injective h)
    change j.val = i.val at he
    have hj := j.isLt
    omega
  have hR (i : Fin (NativeProgrammableReadout.width p.data p.reports))
      (hi : p.data ≤ i.val) : x (L.readout i) = false := by
    apply hs x hx
    rintro ⟨j, h⟩
    have he := congrArg Fin.val (L.readout.injective ((L.dataAgreement j).symm.trans h))
    change j.val = i.val at he
    have hj := j.isLt
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    change x (W.localBank j) = false
    apply hs x hx
    rintro ⟨i, he⟩
    exact W.offGate j _ he.symm
  · exact cvqcPrivate10_clean_after_data (x ∘ L.program) hG
  · apply cvqcPrivate10_clean_after_data (x ∘ L.readout)
    exact fun i hi => hR i (Nat.le_trans (Nat.le_add_right ..) hi)
  · rintro ⟨i, hi⟩
    exact Bool.false_ne_true ((hR (NativeProgrammableReadout.report p.data p.reports i)
      (Nat.le_add_right ..)).symm.trans hi)
  · intro i
    apply hG
    change p.data ≤ p.data + _ + _
    omega
  · intro i
    apply hR
    change p.data ≤ p.data + p.reports + _ + _
    omega

theorem HonestRSPSchedule.tagInterpreterReady (ψ : QState (d.tag.width A)) (hs : d.outsideDataZero A ψ) :
    TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ :=
  d.tag.pipeline.ready_of_outsideDataZero A ψ hs

/-- Each actual source-only path of the scheduled prover begins the tag
round with the required clean workspace. -/
theorem HonestRSPSchedule.path_tag_ready (messages : ℕ → Str) (p : NativeFixedTranscript.Path (d.prover A) 0 (2 * d.attempts)) :
    TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false)
      (NativeFixedTranscript.pathState (d.prover A) messages 0 (2 * d.attempts) p (zeroState (d.prover A).n)) :=
  d.tagInterpreterReady A _ (d.path_outsideDataZero A messages 0 _ p (by omega) _ (cvqcPrivate10_zero_supported A d))

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestBankProduct


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem cvqcPrivate11_relocated_reportLength {n m : ℕ} (offset : ℕ) (fits : offset + n ≤ m) (step : RoundStep n) :
    (relocateStep offset fits step).outW.length = step.outW.length := List.length_map _

/-- Classical report coordinates of a contiguous relocation, in their original order. -/
def relocateReport {n m : ℕ} (offset : ℕ) (fits : offset + n ≤ m) (step : RoundStep n)
    (a : Qubits step.outW.length) : Qubits (relocateStep offset fits step).outW.length :=
  a ∘ Fin.cast (cvqcPrivate11_relocated_reportLength offset fits step)

theorem relocateReport_words {n m : ℕ} (offset : ℕ) (fits : offset + n ≤ m) (step : RoundStep n)
    (a : Qubits step.outW.length) : List.ofFn (relocateReport offset fits step a) = List.ofFn a := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_ofFn, cvqcPrivate11_relocated_reportLength]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    rfl

/-- Relocating a measured round onto one bank acts on that bank's state and
leaves any independent spectator amplitudes unchanged. -/
theorem relocate_project_product {n m : ℕ} (offset : ℕ) (fits : offset + n ≤ m) (step : RoundStep n)
    (msg : Str) (state : QState n) (rest : QState m) (a : Qubits step.outW.length)
    (hRest : ∀ (x : Qubits m) (y : Qubits n), rest (Steane.replaceBits (wireOffset offset fits) x y) = rest x) :
    let e := wireOffset offset fits
    let moved := relocateStep offset fits step
    let seed : QState m := fun x => state (x ∘ e) * rest x
    NativeFixedTranscript.response (some moved) msg seed (relocateReport offset fits step a) =
      fun x => NativeFixedTranscript.response (some step) msg state a (x ∘ e) * rest x := by
  let e := wireOffset offset fits
  let moved := relocateStep offset fits step
  have hLen : moved.outW.length = step.outW.length := cvqcPrivate11_relocated_reportLength offset fits step
  let seed : QState m := fun x => state (x ∘ e) * rest x
  funext x
  have hRun : runLayered moved.circ (loadX moved.inW (padEnc msg) seed) x =
      runLayered step.circ (loadX step.inW (padEnc msg) state) (x ∘ e) * rest x := by
    rw [relocateStep_response]
    have hFiber : (fun y => seed (Steane.replaceBits e x y)) = rest x • state := by
      funext y
      have hSub : Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside _ _ _)
      change state (Steane.replaceBits e x y ∘ e) * rest (Steane.replaceBits e x y) = rest x * state y
      rw [hSub, hRest]
      exact mul_comm _ _
    rw [hFiber]
    have hLoad : loadX step.inW (padEnc msg) (rest x • state) = rest x • loadX step.inW (padEnc msg) state := rfl
    rw [hLoad, Steane.runLayered_smul]
    exact mul_comm _ _
  have hProj : (∀ j, x (moved.outW.get j) = relocateReport offset fits step a j) ↔
      (∀ j : Fin step.outW.length, (x ∘ e) (step.outW.get j) = a j) := by
    have hAt (j : Fin moved.outW.length) : x (moved.outW.get j) = (x ∘ e) (step.outW.get (Fin.cast hLen j)) := by
      change x ((step.outW.map e)[j.val]) = x (e step.outW[(Fin.cast hLen j).val])
      simp only [List.getElem_map, Fin.val_cast]
    constructor
    · intro h j
      have hj := h (Fin.cast hLen.symm j)
      rw [hAt] at hj
      simpa only [relocateReport, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using hj
    · intro h j
      rw [hAt]
      exact h (Fin.cast hLen j)
  change project moved.outW (relocateReport offset fits step a)
    (runLayered moved.circ (loadX moved.inW (padEnc msg) seed)) x =
      project step.outW a (runLayered step.circ (loadX step.inW (padEnc msg) state)) (x ∘ e) * rest x
  unfold project
  rw [if_congr hProj hRun rfl]
  split <;> simp

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

/-- The two local source steps, indexed in each attempt's chronological order. -/
def HonestRSPSchedule.localStep (j : Fin 2) : RoundStep d.attempt.n :=
  d.attempt.steps.get (Fin.cast d.twoRounds.symm j)

/-- The exact physical step lookup at each source attempt and slot. -/
theorem HonestRSPSchedule.source_lookup (i : Fin d.attempts) (j : Fin 2) :
    (d.prover A).steps[2 * i.val + j.val]? = some
      (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j)) := by
  let row (k : Fin d.attempts) := d.attempt.steps.map
    (relocateStep (d.attemptOffset A k.val) (d.attemptAmbient A k))
  let slots := List.finRange d.attempts
  have hi : i.val < slots.length := by simpa only [slots, List.length_finRange] using i.isLt
  have hLen (l : List (Fin d.attempts)) : (l.flatMap row).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.flatMap_cons, List.length_append, row, List.length_map, d.twoRounds, ih, List.length_cons]
      omega
  have hSplit : slots = slots.take i.val ++ slots[i.val] :: slots.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hAt : slots[i.val] = i := by
    apply Fin.ext
    simp [slots]
  have hPrefix : ((slots.take i.val).flatMap row).length = 2 * i.val := by
    rw [hLen, List.length_take, Nat.min_eq_left hi.le]
  have hRow : (row i).length = 2 := by simp only [row, List.length_map, d.twoRounds]
  have hBefore : 2 * i.val + j.val < (d.sourceSteps A).length := by
    rw [d.sourceSteps_length A]
    have h := i.isLt
    have hj := j.isLt
    omega
  change 2 * i.val + j.val < (slots.flatMap row).length at hBefore
  change ((slots.flatMap row) ++ [d.tag.step A])[2 * i.val + j.val]? = _
  rw [List.getElem?_append_left hBefore]
  rw [hSplit, hAt, List.flatMap_append, List.flatMap_cons, List.getElem?_append_right (by omega), hPrefix,
    show 2 * i.val + j.val - 2 * i.val = j.val from by omega,
    List.getElem?_append_left (by rw [hRow]; exact j.isLt)]
  rw [List.getElem?_eq_getElem (by rw [hRow]; exact j.isLt)]
  change some ((d.attempt.steps.map (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i)))[j.val]) = _
  simp only [List.getElem_map, HonestRSPSchedule.localStep, List.get_eq_getElem]
  rfl

/-- Product of the independent attempt banks, with zero on every unused
physical coordinate of the persistent register. -/
def HonestRSPSchedule.bankState (states : Fin d.attempts → QState d.attempt.n) : QState (d.tag.width A) := fun x =>
  (∏ i, states i (x ∘ d.attemptWire A i)) *
    if ∀ j, (¬∃ i k, d.attemptWire A i k = j) → x j = false then 1 else 0

/-- The scheduled prover begins in the product of fresh attempt banks. -/
theorem HonestRSPSchedule.bankState_zero :
    d.bankState A (fun _ => zeroState d.attempt.n) = zeroState (d.tag.width A) := by
  funext x
  by_cases hx : x = (fun _ => false)
  · subst x
    simp [HonestRSPSchedule.bankState, zeroState, Function.comp_def]
  · rw [zeroState, if_neg hx]
    unfold HonestRSPSchedule.bankState
    by_cases hOutside : ∀ j, (¬∃ i k, d.attemptWire A i k = j) → x j = false
    · have hSome : ∃ i : Fin d.attempts, (x ∘ d.attemptWire A i) ≠ (fun _ => false) := by
        by_contra h
        apply hx
        funext j
        by_cases hInside : ∃ i k, d.attemptWire A i k = j
        · obtain ⟨i, k, rfl⟩ := hInside
          have hi : x ∘ d.attemptWire A i = (fun _ => false) := by
            by_contra hn
            exact h ⟨i, hn⟩
          exact congrFun hi k
        · exact hOutside j hInside
      obtain ⟨i, hi⟩ := hSome
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [zeroState, if_neg hi, zero_mul]
    · simp only [if_neg hOutside, mul_zero]

/-- Each actual attempt round updates exactly its own factor, including the
literal projected reply. -/
theorem HonestRSPSchedule.bankState_response (states : Fin d.attempts → QState d.attempt.n)
    (i : Fin d.attempts) (step : RoundStep d.attempt.n) (msg : Str) (a : Qubits step.outW.length) :
    let moved := relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) step
    NativeFixedTranscript.response (some moved) msg (d.bankState A states)
      (relocateReport (d.attemptOffset A i.val) (d.attemptAmbient A i) step a) =
        d.bankState A (Function.update states i (NativeFixedTranscript.response (some step) msg (states i) a)) := by
  let rest (x : Qubits (d.tag.width A)) :=
    (∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i, states j (x ∘ d.attemptWire A j)) *
      if ∀ j, (¬∃ a b, d.attemptWire A a b = j) → x j = false then 1 else 0
  have hRest (x : Qubits (d.tag.width A)) (y : Qubits d.attempt.n) :
      rest (Steane.replaceBits (d.attemptWire A i) x y) = rest x := by
    have hProd :
        (∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i,
          states j (Steane.replaceBits (d.attemptWire A i) x y ∘ d.attemptWire A j)) =
        ∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i, states j (x ∘ d.attemptWire A j) := by
      apply Finset.prod_congr rfl
      intro j hj
      congr 1
      funext k
      exact Steane.replaceBits_outside _ _ _ _ (fun ⟨l, hl⟩ =>
        d.attemptWire_disjoint A i j (Finset.ne_of_mem_erase hj).symm l k hl)
    have hBit (j : Fin (d.tag.width A)) (hj : ¬∃ a b, d.attemptWire A a b = j) :
        Steane.replaceBits (d.attemptWire A i) x y j = x j :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => hj ⟨i, k, hk⟩)
    unfold rest
    rw [hProd]
    congr 1
    apply if_congr _ rfl rfl
    exact ⟨fun h j hj => (hBit j hj).symm.trans (h j hj), fun h j hj => (hBit j hj).trans (h j hj)⟩
  have hStart : d.bankState A states = fun x => states i (x ∘ d.attemptWire A i) * rest x := by
    funext x
    unfold HonestRSPSchedule.bankState rest
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc]
  dsimp only
  rw [hStart]
  trans (fun x => NativeFixedTranscript.response (some step) msg (states i) a (x ∘ d.attemptWire A i) * rest x)
  · exact relocate_project_product (d.attemptOffset A i.val) (d.attemptAmbient A i) step msg (states i) rest a hRest
  let updated := NativeFixedTranscript.response (some step) msg (states i) a
  funext x
  have hProd : (∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i,
      (Function.update states i updated) j (x ∘ d.attemptWire A j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i, states j (x ∘ d.attemptWire A j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  change updated (x ∘ d.attemptWire A i) * rest x = d.bankState A (Function.update states i updated) x
  unfold HonestRSPSchedule.bankState rest
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, hProd, mul_assoc]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTapeProduct


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

abbrev HonestRSPSchedule.AttemptOutcome := Qubits (d.localStep 0).outW.length × Qubits (d.localStep 1).outW.length

private def cvqcPrivate12_transportOutcome {n : ℕ} {s t : Option (RoundStep n)} (h : s = t) (a : Outcome t) : Outcome s :=
  h.symm ▸ a

private theorem cvqcPrivate12_response_transportOutcome {n : ℕ} {s t : Option (RoundStep n)} (h : s = t)
    (msg : Str) (ψ : QState n) (a : Outcome t) : response s msg ψ (cvqcPrivate12_transportOutcome h a) = response t msg ψ a := by
  cases h
  rfl

private theorem cvqcPrivate12_reply_transportOutcome {n : ℕ} {s t : Option (RoundStep n)} (h : s = t) (a : Outcome t) :
    reply s (cvqcPrivate12_transportOutcome h a) = reply t a := by
  cases h
  rfl

private def cvqcPrivate12_placedOutcome (i : Fin d.attempts) (j : Fin 2) (a : Qubits (d.localStep j).outW.length) :
    Outcome (d.prover A).steps[2 * i.val + j.val]? :=
  cvqcPrivate12_transportOutcome (d.source_lookup A i j) (relocateReport (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j) a)

private theorem cvqcPrivate12_placedOutcome_response (states : Fin d.attempts → QState d.attempt.n) (i : Fin d.attempts)
    (j : Fin 2) (msg : Str) (a : Qubits (d.localStep j).outW.length) :
    response (d.prover A).steps[2 * i.val + j.val]? msg (d.bankState A states) (cvqcPrivate12_placedOutcome A d i j a) =
      d.bankState A (Function.update states i (response (some (d.localStep j)) msg (states i) a)) := by
  calc
    _ = response (some (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j))) msg
          (d.bankState A states) (relocateReport (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j) a) :=
      cvqcPrivate12_response_transportOutcome (d.source_lookup A i j) msg (d.bankState A states) _
    _ = _ := d.bankState_response A states i (d.localStep j) msg a

private theorem cvqcPrivate12_placedOutcome_reply (i : Fin d.attempts) (j : Fin 2) (a : Qubits (d.localStep j).outW.length) :
    reply (d.prover A).steps[2 * i.val + j.val]? (cvqcPrivate12_placedOutcome A d i j a) = List.ofFn a := by
  calc
    _ = reply (some (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j)))
        (relocateReport (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j) a) :=
      cvqcPrivate12_reply_transportOutcome (d.source_lookup A i j) _
    _ = _ := relocateReport_words _ _ _ _

/-- A complete physical path through a consecutive block of source attempts,
with each response given in its local attempt coordinates. -/
def HonestRSPSchedule.sourcePath (reports : Fin d.attempts → d.AttemptOutcome) :
    (start count : ℕ) → start + count ≤ d.attempts → Path (d.prover A) (2 * start) (2 * count)
  | _, 0, _ => ()
  | start, count + 1, h =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    ⟨cvqcPrivate12_placedOutcome A d i 0 (reports i).1, cvqcPrivate12_placedOutcome A d i 1 (reports i).2,
      sourcePath reports (start + 1) count (by omega)⟩

/-- The fixed verifier tape supplies both local messages for one attempt. -/
def HonestRSPSchedule.attemptState (messages : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (i : Fin d.attempts) (start : QState d.attempt.n) : QState d.attempt.n :=
  response (some (d.localStep 1)) (messages (2 * i.val + 1))
    (response (some (d.localStep 0)) (messages (2 * i.val)) start (reports i).1) (reports i).2

/-- The physical path is the product of its prepared local states, even when
all report histories have been projected and with the actual fixed messages. -/
theorem HonestRSPSchedule.sourcePath_state (messages : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (start count : ℕ) (h : start + count ≤ d.attempts) (initial : Fin d.attempts → QState d.attempt.n) :
    pathState (d.prover A) messages (2 * start) (2 * count) (d.sourcePath A reports start count h) (d.bankState A initial) =
      d.bankState A (fun i => if start ≤ i.val ∧ i.val < start + count then
        d.attemptState messages reports i (initial i) else initial i) := by
  induction count generalizing start initial with
  | zero =>
    have hEmpty (i : Fin d.attempts) : ¬(start ≤ i.val ∧ i.val < start + 0) := by omega
    simp only [pathState, hEmpty, if_false]
    rfl
  | succ count ih =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    let s := response (some (d.localStep 0)) (messages (2 * start)) (initial i) (reports i).1
    let t := d.attemptState messages reports i (initial i)
    change pathState (d.prover A) messages (2 * start + 1 + 1) (2 * count)
      (d.sourcePath A reports (start + 1) count (by omega))
      (response (d.prover A).steps[2 * start + 1]? (messages (2 * start + 1))
        (response (d.prover A).steps[2 * start]? (messages (2 * start)) (d.bankState A initial)
          (cvqcPrivate12_placedOutcome A d i 0 (reports i).1)) (cvqcPrivate12_placedOutcome A d i 1 (reports i).2)) = _
    rw [show response (d.prover A).steps[2 * start]? (messages (2 * start)) (d.bankState A initial)
      (cvqcPrivate12_placedOutcome A d i 0 (reports i).1) = d.bankState A (Function.update initial i s) from
        cvqcPrivate12_placedOutcome_response A d initial i 0 _ _]
    rw [show response (d.prover A).steps[2 * start + 1]? (messages (2 * start + 1))
      (d.bankState A (Function.update initial i s)) (cvqcPrivate12_placedOutcome A d i 1 (reports i).2) =
        d.bankState A (Function.update initial i t) from by
      rw [show response (d.prover A).steps[2 * start + 1]? (messages (2 * start + 1))
        (d.bankState A (Function.update initial i s)) (cvqcPrivate12_placedOutcome A d i 1 (reports i).2) = _ from
        cvqcPrivate12_placedOutcome_response A d (Function.update initial i s) i 1 _ _]
      rw [Function.update_self, Function.update_idem]
      rfl]
    change pathState (d.prover A) messages (2 * (start + 1)) (2 * count)
      (d.sourcePath A reports (start + 1) count (by omega)) (d.bankState A (Function.update initial i t)) = _
    rw [ih (start + 1) (by omega) (Function.update initial i t)]
    apply congrArg (d.bankState A)
    funext j
    by_cases hj : j = i
    · subst j
      simp only [i, Function.update_self, Nat.le_refl, true_and]
      rw [if_neg (by omega), if_pos (by omega)]
    · rw [Function.update_of_ne hj]
      have hNe : j.val ≠ start := fun he => hj (Fin.ext he)
      have hSame : (start + 1 ≤ j.val ∧ j.val < start + 1 + count) ↔
          (start ≤ j.val ∧ j.val < start + (count + 1)) := by omega
      rw [if_congr hSame rfl rfl]

/-- The paired product retains the exact ordered words from both source
replies, with no local decoding in the prover. -/
theorem HonestRSPSchedule.sourcePath_transcript (messages : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (start count : ℕ) (h : start + count ≤ d.attempts) :
    pathTranscript (d.prover A) messages (2 * start) (2 * count) (d.sourcePath A reports start count h) =
      (List.finRange count).flatMap (fun j =>
        let i : Fin d.attempts := ⟨start + j.val, by have hj := j.isLt; omega⟩
        [(messages (2 * i.val), List.ofFn (reports i).1), (messages (2 * i.val + 1), List.ofFn (reports i).2)]) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    change (messages (2 * start), reply (d.prover A).steps[2 * start]? (cvqcPrivate12_placedOutcome A d i 0 (reports i).1)) ::
      (messages (2 * start + 1), reply (d.prover A).steps[2 * start + 1]? (cvqcPrivate12_placedOutcome A d i 1 (reports i).2)) ::
        pathTranscript (d.prover A) messages (2 * (start + 1)) (2 * count)
          (d.sourcePath A reports (start + 1) count (by omega)) = _
    rw [show reply (d.prover A).steps[2 * start]? (cvqcPrivate12_placedOutcome A d i 0 (reports i).1) = _ from
      cvqcPrivate12_placedOutcome_reply A d i 0 _, show reply (d.prover A).steps[2 * start + 1]?
        (cvqcPrivate12_placedOutcome A d i 1 (reports i).2) = _ from cvqcPrivate12_placedOutcome_reply A d i 1 _, ih (start + 1) (by omega)]
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    simp only [List.cons_append, List.nil_append]
    congr 2
    apply congrArg (List.flatMap · (List.finRange count))
    funext j
    have hi : (⟨start + 1 + j.val, by have hj := j.isLt; omega⟩ : Fin d.attempts) =
        ⟨start + j.succ.val, by have hj := j.isLt; omega⟩ := Fin.ext (by simp; omega)
    have hVal : start + 1 + j.val = start + j.succ.val := congrArg Fin.val hi
    simp only [hVal]

private theorem cvqcPrivate12_transportOutcome_bijective {n : ℕ} {s t : Option (RoundStep n)} (h : s = t) :
    Function.Bijective (cvqcPrivate12_transportOutcome h) := by
  cases h
  exact Function.bijective_id

private theorem cvqcPrivate12_placedOutcome_bijective (i : Fin d.attempts) (j : Fin 2) :
    Function.Bijective (cvqcPrivate12_placedOutcome A d i j) := by
  let s := d.localStep j
  let base := d.attemptOffset A i.val
  let fits := d.attemptAmbient A i
  have hLen : (relocateStep base fits s).outW.length = s.outW.length := List.length_map _
  have hLocal : Function.Bijective (relocateReport base fits s) := by
    constructor
    · intro u v he
      exact List.ofFn_injective ((relocateReport_words base fits s u).symm.trans
        ((congrArg List.ofFn he).trans (relocateReport_words base fits s v)))
    · intro u
      refine ⟨u ∘ Fin.cast hLen.symm, ?_⟩
      funext k
      simp only [relocateReport, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  exact (cvqcPrivate12_transportOutcome_bijective (d.source_lookup A i j)).comp hLocal

private theorem cvqcPrivate12_sourcePath_congr (a b : Fin d.attempts → d.AttemptOutcome)
    (start count : ℕ) (h : start + count ≤ d.attempts)
    (hEq : ∀ j : Fin d.attempts, start ≤ j.val → j.val < start + count → a j = b j) :
    d.sourcePath A a start count h = d.sourcePath A b start count h := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    have hi := hEq i (by exact le_rfl) (by change start < start + (count + 1); omega)
    have hTail := ih (start + 1) (by omega) (fun j hj hj' => hEq j (by omega) (by omega))
    change (cvqcPrivate12_placedOutcome A d i 0 (a i).1, cvqcPrivate12_placedOutcome A d i 1 (a i).2,
      d.sourcePath A a (start + 1) count (by omega)) =
      (cvqcPrivate12_placedOutcome A d i 0 (b i).1, cvqcPrivate12_placedOutcome A d i 1 (b i).2,
        d.sourcePath A b (start + 1) count (by omega))
    rw [hi, hTail]

private theorem cvqcPrivate12_sourcePath_response_eq (a b : Fin d.attempts → d.AttemptOutcome)
    (start count : ℕ) (h : start + count ≤ d.attempts)
    (hEq : d.sourcePath A a start count h = d.sourcePath A b start count h)
    (j : Fin d.attempts) (hLo : start ≤ j.val) (hHi : j.val < start + count) : a j = b j := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    change (cvqcPrivate12_placedOutcome A d i 0 (a i).1, cvqcPrivate12_placedOutcome A d i 1 (a i).2,
      d.sourcePath A a (start + 1) count (by omega)) =
      (cvqcPrivate12_placedOutcome A d i 0 (b i).1, cvqcPrivate12_placedOutcome A d i 1 (b i).2,
        d.sourcePath A b (start + 1) count (by omega)) at hEq
    by_cases hJ : j.val = start
    · have hj : j = i := Fin.ext hJ
      rw [hj]
      exact Prod.ext ((cvqcPrivate12_placedOutcome_bijective A d i 0).1 (congrArg Prod.fst hEq))
        ((cvqcPrivate12_placedOutcome_bijective A d i 1).1 (congrArg (fun p => p.2.1) hEq))
    · exact ih (start + 1) (by omega) (congrArg (fun p => p.2.2) hEq) (by omega) (by omega)

private theorem cvqcPrivate12_sourcePath_surjective (start count : ℕ) (h : start + count ≤ d.attempts) :
    Function.Surjective (fun a => d.sourcePath A a start count h) := by
  induction count generalizing start with
  | zero => rintro ⟨⟩; exact ⟨fun _ => (fun _ => false, fun _ => false), rfl⟩
  | succ count ih =>
    rintro ⟨u, v, tail⟩
    let i : Fin d.attempts := ⟨start, by omega⟩
    obtain ⟨ua, hu⟩ := (cvqcPrivate12_placedOutcome_bijective A d i 0).2 u
    obtain ⟨va, hv⟩ := (cvqcPrivate12_placedOutcome_bijective A d i 1).2 v
    obtain ⟨a, ha⟩ := ih (start + 1) (by omega) tail
    let b := Function.update a i (ua, va)
    have hTail : d.sourcePath A b (start + 1) count (by omega) = tail := by
      rw [← ha]
      apply cvqcPrivate12_sourcePath_congr
      intro j hj _
      have hNe : j ≠ i := by intro hji; subst j; change start + 1 ≤ start at hj; omega
      exact Function.update_of_ne hNe ..
    refine ⟨b, ?_⟩
    change (cvqcPrivate12_placedOutcome A d i 0 (b i).1, cvqcPrivate12_placedOutcome A d i 1 (b i).2,
      d.sourcePath A b (start + 1) count (by omega)) = (u, v, tail)
    simp only [b, Function.update_self, hu, hv, hTail]

/-- Every literal source-prefix path is represented by one genuine pair of
local reports for each independently allocated attempt. -/
def HonestRSPSchedule.sourcePaths : (Fin d.attempts → d.AttemptOutcome) ≃ Path (d.prover A) 0 (2 * d.attempts) :=
  Equiv.ofBijective (fun a => d.sourcePath A a 0 d.attempts (by omega))
    ⟨fun a b h => funext fun i => cvqcPrivate12_sourcePath_response_eq A d a b 0 d.attempts (by omega) h i (by omega) (by
      simpa only [Nat.zero_add] using i.isLt), cvqcPrivate12_sourcePath_surjective A d 0 d.attempts (by omega)⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestBankMass


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

/-- Every ordered attempt coordinate in one simultaneous embedding into the
persistent register. The Bell interpreter uses an ordered subset of this bank. -/
def HonestRSPSchedule.allAttemptWires : Fin (d.attempts * d.attempt.n) ↪ Fin (d.tag.width A) :=
  finProdFinEquiv.symm.toEmbedding.trans {
    toFun := fun p => d.attemptWire A p.1 p.2
    inj' := by
      intro p q h
      have hIdx : p.1 = q.1 := by
        by_contra hNe
        exact d.attemptWire_disjoint A p.1 q.1 hNe p.2 q.2 h
      apply Prod.ext hIdx
      exact (d.attemptWire A p.1).injective (h.trans (congrArg (fun k => d.attemptWire A k q.2) hIdx).symm) }

private theorem cvqcPrivate13_allAttemptWires_at (i : Fin d.attempts) (j : Fin d.attempt.n) :
    d.allAttemptWires A (finProdFinEquiv (i, j)) = d.attemptWire A i j := by
  simp only [HonestRSPSchedule.allAttemptWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

private theorem cvqcPrivate13_allAttemptWires_range (j : Fin (d.tag.width A)) :
    j ∈ Set.range (d.allAttemptWires A) ↔ ∃ i k, d.attemptWire A i k = j := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective u
    exact ⟨i, k, (cvqcPrivate13_allAttemptWires_at A d i k).symm.trans hu⟩
  · rintro ⟨i, k, hk⟩
    exact ⟨finProdFinEquiv (i, k), (cvqcPrivate13_allAttemptWires_at A d i k).trans hk⟩

private def cvqcPrivate13_unpackAttemptBits : Qubits (d.attempts * d.attempt.n) ≃ (Fin d.attempts → Qubits d.attempt.n) where
  toFun := fun x i j => x (finProdFinEquiv (i, j))
  invFun := fun x j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv := by
    intro x
    funext j
    exact congrArg x (finProdFinEquiv.apply_symm_apply j)
  right_inv := by
    intro x
    funext i j
    exact congrArg (fun p => x p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))

private abbrev cvqcPrivate13_OutsideAttempts := {j : Fin (d.tag.width A) // j ∉ Set.range (d.allAttemptWires A)} → Bool

/-- Split a computational basis assignment into its independent local attempt
registers and the leftover wires. -/
def HonestRSPSchedule.attemptBasis : Qubits (d.tag.width A) ≃
    (Fin d.attempts → Qubits d.attempt.n) × cvqcPrivate13_OutsideAttempts A d :=
  (wireSubsetBasisEquiv (d.allAttemptWires A)).trans ((cvqcPrivate13_unpackAttemptBits d).prodCongr (Equiv.refl _))

theorem HonestRSPSchedule.attemptBasis_apply (x : Qubits (d.tag.width A)) :
    (d.attemptBasis A x).1 = fun i => x ∘ d.attemptWire A i := by
  funext i j
  exact congrArg x (cvqcPrivate13_allAttemptWires_at A d i j)

/-- Package one pure vector per physical attempt. The Born mass factors into
its separate local masses, with the spectator bits still initialized. -/
theorem HonestRSPSchedule.bankState_bornWeight (states : Fin d.attempts → QState d.attempt.n) :
    bornWeight (d.bankState A states) = ∏ i, bornWeight (states i) := by
  let e := d.attemptBasis A
  let output := d.bankState A states
  let B (u : Fin d.attempts → Qubits d.attempt.n) (s : cvqcPrivate13_OutsideAttempts A d) := e.symm (u, s)
  have hEntry (u : Fin d.attempts → Qubits d.attempt.n) (s : cvqcPrivate13_OutsideAttempts A d) :
      output (B u s) = if s = (fun _ => false) then ∏ i, states i (u i) else 0 := by
    have hA : (fun i => (B u s) ∘ d.attemptWire A i) = u :=
      (d.attemptBasis_apply A (B u s)).symm.trans (congrArg Prod.fst (e.apply_symm_apply (u, s)))
    have hB : (fun j : {j : Fin (d.tag.width A) // j ∉ Set.range (d.allAttemptWires A)} => B u s j.val) = s :=
      congrArg Prod.snd (e.apply_symm_apply (u, s))
    have hZero : (∀ j, (¬∃ i k, d.attemptWire A i k = j) → (B u s) j = false) ↔ s = (fun _ => false) := by
      constructor
      · intro h
        funext j
        rw [← hB]
        exact h j.val (fun hj => j.2 ((cvqcPrivate13_allAttemptWires_range A d j.val).2 hj))
      · intro h j hj
        let v : {j : Fin (d.tag.width A) // j ∉ Set.range (d.allAttemptWires A)} :=
          ⟨j, fun hj' => hj ((cvqcPrivate13_allAttemptWires_range A d j).1 hj')⟩
        exact (congrFun hB v).trans (congrFun h v)
    unfold output HonestRSPSchedule.bankState
    simp only [← fun i => congrFun hA i]
    rw [if_congr hZero rfl rfl]
    split <;> simp
  change (∑ x : Qubits (d.tag.width A), ‖output x‖ ^ 2) = _
  rw [← e.symm.sum_comp (fun x => ‖output x‖ ^ 2), Fintype.sum_prod_type]
  have hOne (u : Fin d.attempts → Qubits d.attempt.n) :
      (∑ s : cvqcPrivate13_OutsideAttempts A d, ‖output (B u s)‖ ^ 2) = ∏ i, ‖states i (u i)‖ ^ 2 := by
    simp_rw [hEntry]
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hNorm : ‖(∏ i, states i (u i))‖ = ∏ i, ‖states i (u i)‖ := norm_prod _ _
      simp only [if_true, hNorm, Finset.prod_pow]
    · intro s _ hs
      simp [hs]
    · simp
  change (∑ u, ∑ s, ‖output (B u s)‖ ^ 2) = _
  simp_rw [hOne]
  exact (Fintype.prod_sum (fun i (x : Qubits d.attempt.n) => ‖states i x‖ ^ 2)).symm

/-- The actual fixed-tape prefix Born weight is the product of its local
attempt weights, in genuine chronological report coordinates. -/
theorem HonestRSPSchedule.sourcePaths_bornWeight (messages : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome) :
    bornWeight (pathState (d.prover A) messages 0 (2 * d.attempts) (d.sourcePaths A reports) (zeroState (d.prover A).n)) =
      ∏ i, bornWeight (d.attemptState messages reports i (zeroState d.attempt.n)) := by
  have hStart : zeroState (d.prover A).n = d.bankState A (fun _ => zeroState d.attempt.n) := (d.bankState_zero A).symm
  rw [hStart]
  change bornWeight (pathState (d.prover A) messages (2 * 0) (2 * d.attempts)
    (d.sourcePath A reports 0 d.attempts (by omega)) (d.bankState A (fun _ => zeroState d.attempt.n))) = _
  have hState := d.sourcePath_state A messages reports 0 d.attempts (by omega) (fun _ => zeroState d.attempt.n)
  simp only [Nat.zero_le, Nat.zero_add, Fin.isLt, and_self, if_true] at hState
  exact (congrArg (fun ψ : QState (d.tag.width A) => bornWeight ψ) hState).trans (d.bankState_bornWeight A _)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPhysicalPrefixReplay


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Before the tag message, the literal verifier packet or follow-up question
can be read from the fixed private tape and its round number. -/
def rspIndexedMessage (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (tape : Str) (round : ℕ) : Str :=
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let request := rspIndexedRequest C₀ d modes coins (round / 2)
  if round % 2 = 0 then rspAttemptFirstPacket request (coins (round / 2)) else request.secondMessage

theorem rspVerifierNext_eq_indexedMessage (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hPrefix : raw.length < 2 * rspAttemptCount C₀ modes.length d) :
    rspVerifierNext S κ L bits C₀ d r modes decode tape raw =
      rspIndexedMessage S κ L bits C₀ d modes tape raw.length := by
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let state := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
  have hCount : state.attempts = raw.length / 2 := rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw
  have hRetained : state.retained.length =
      (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length (raw.length / 2)).length := by
    unfold state
    rw [rspVerifierPrefixLog_eq_indexed]
    simp [rspIndexedLog, coins]
  have hReq : rspAttemptRequest C₀ d modes state (coins state.attempts) =
      rspIndexedRequest C₀ d modes coins (raw.length / 2) := by
    change rspAttemptRequestAtCount C₀ d modes state.retained.length (coins state.attempts) = _
    rw [hRetained, hCount]
    rfl
  have hEarly : state.attempts < rspAttemptCount C₀ modes.length d := by rw [hCount]; omega
  change (if state.attempts < rspAttemptCount C₀ modes.length d then _ else _) = _
  rw [if_pos hEarly]
  change (if raw.length % 2 = 0 then rspAttemptFirstPacket
    (rspAttemptRequest C₀ d modes state (coins state.attempts)) (coins state.attempts)
    else (rspAttemptRequest C₀ d modes state (coins state.attempts)).secondMessage) = _
  rw [hReq, hCount]
  rfl

/-- On a fixed private tape, use the actual verifier prefix messages and
test an arbitrary counter event of the original completed-attempt log. -/
def rspPrefixTapeParty (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (event : RSPAttemptLog → Bool) : ClassicalParty :=
  NativeFixedTranscript.party
    (fun tr => rspVerifierNext S κ L bits C₀ d r modes decode tape (tr.map Prod.snd))
    (fun tr => event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (tr.map Prod.snd)))

/-- Physical transcript probabilities of the original verifier prefix are the
Born masses of its indexed-message path states, with the original reply words. -/
theorem rspPrefixTapeParty_eq_paths (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (event : RSPAttemptLog → Bool) (P : Prover) (rounds : ℕ)
    (hRounds : rounds ≤ 2 * rspAttemptCount C₀ modes.length d) :
    let msgs := rspIndexedMessage S κ L bits C₀ d modes tape
    runParty (rspPrefixTapeParty S κ L bits C₀ d r modes decode tape event) P rounds (some [true]) =
      ∑ a : NativeFixedTranscript.Path P 0 rounds,
        if event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
          ((NativeFixedTranscript.pathTranscript P msgs 0 rounds a).map Prod.snd))
        then bornWeight (NativeFixedTranscript.pathState P msgs 0 rounds a (zeroState P.n)) else 0 := by
  dsimp only
  unfold runParty rspPrefixTapeParty
  exact NativeFixedTranscript.runFrom_eq_paths P _ _ _ (2 * rspAttemptCount C₀ modes.length d)
    (fun tr h => by
      simpa only [List.length_map] using rspVerifierNext_eq_indexedMessage S κ L bits C₀ d r modes decode
        tape (tr.map Prod.snd) (by simpa only [List.length_map] using h))
    0 rounds [] rfl (by simpa only [Nat.zero_add] using hRounds) _

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestCounterLaw


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem cvqcPrivate15_filter_range_card (f : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter f).length = ∑ i : Fin n, (f i.val).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    cases h : f n <;> simp [h]

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The three observable counter events retain neither the private decoded
label nor the physical outcome array. -/
def rspOutcomeClass (C₀ d : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (i : ℕ) : Fin 3 :=
  if rspIndexedChoice C₀ modes.length d coins i then 0 else
    if rspIndexedWin decode C₀ d modes coins replies i then 2 else 1

private theorem cvqcPrivate15_rsp_class_keep (C₀ d : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (i : ℕ) :
    rspIdealKeep (rspOutcomeClass C₀ d modes decode coins replies i) =
      (rspIndexedChoice C₀ modes.length d coins i).toNat := by
  unfold rspOutcomeClass
  cases rspIndexedChoice C₀ modes.length d coins i
  · cases rspIndexedWin decode C₀ d modes coins replies i <;> simp only [Bool.false_eq_true, if_false,
      if_true, Bool.toNat_false, Nat.cast_zero] <;> rfl
  · simp only [if_true, Bool.toNat_true, Nat.cast_one]
    rfl

private theorem cvqcPrivate15_rsp_class_deficit (C₀ d : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (i : ℕ) (ω : ℝ) :
    rspIdealDeficit ω (rspOutcomeClass C₀ d modes decode coins replies i) =
      ω * (!(rspIndexedChoice C₀ modes.length d coins i)).toNat - (rspIndexedWin decode C₀ d modes coins replies i).toNat := by
  unfold rspOutcomeClass
  cases h : rspIndexedChoice C₀ modes.length d coins i
  · cases rspIndexedWin decode C₀ d modes coins replies i <;> simp [rspIdealDeficit]
  · have hk : rspChoosePreparation C₀ modes.length d (coins i).keep = true := h
    have hw : rspIndexedWin decode C₀ d modes coins replies i = false := by
      simp [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, hk]
    simp [rspIdealDeficit, hw]

/-- Exact equivalence of the literal replayed checks and the three-event
retention/deficit test used in the source concentration bound. -/
theorem rspIndexedChecks_iff (C₀ d : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (N : ℕ)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length d) :
    let ω := (22 + Real.sqrt 2) / 24
    let z (i : Fin N) := rspOutcomeClass C₀ d modes decode coins replies i.val
    rspAttemptChecks C₀ d modes.length (rspIndexedLog decode C₀ d modes coins replies N) = true ↔
      (modes.length : ℝ) ≤ (∑ i, rspIdealKeep (z i)) ∧
        (∑ i, rspIdealDeficit ω (z i)) ≤ rspScoreTolerance C₀ modes.length d * rspAttemptCount C₀ modes.length d := by
  let ω := (22 + Real.sqrt 2) / 24
  let z (i : Fin N) := rspOutcomeClass C₀ d modes decode coins replies i.val
  let log := rspIndexedLog decode C₀ d modes coins replies N
  let choose := rspIndexedChoice C₀ modes.length d coins
  let win := rspIndexedWin decode C₀ d modes coins replies
  have hKept : log.retained.length = min modes.length (∑ i : Fin N, (choose i.val).toNat) := by
    simp only [log, rspIndexedLog, rspKeptIndices, List.length_reverse, List.length_map, List.length_take]
    exact congrArg (min modes.length) (cvqcPrivate15_filter_range_card choose N)
  have hTests : log.tests = ∑ i : Fin N, (!(choose i.val)).toNat := cvqcPrivate15_filter_range_card (fun i => !(choose i)) N
  have hWins : log.wins = ∑ i : Fin N, (win i.val).toNat := cvqcPrivate15_filter_range_card win N
  have hCount : (∑ i, rspIdealKeep (z i)) = ((∑ i : Fin N, (choose i.val).toNat : ℕ) : ℝ) := by
    simp only [z, cvqcPrivate15_rsp_class_keep, Nat.cast_sum, choose]
  have hDeficit : (∑ i, rspIdealDeficit ω (z i)) = ω * log.tests - log.wins := by
    simp only [z, cvqcPrivate15_rsp_class_deficit, Finset.sum_sub_distrib, ← Finset.mul_sum, hTests, hWins, Nat.cast_sum, choose, win]
  change rspAttemptChecks C₀ d modes.length log = true ↔ _
  rw [rspAttemptChecks_iff C₀ d modes.length log hCal, hKept, hCount, hDeficit]
  rw [le_min_iff, Nat.cast_le]
  simp only [le_refl, true_and]
  rfl

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

private def cvqcPrivate15_localReply (reports : Fin d.attempts → d.AttemptOutcome) (i : Fin d.attempts) : Str × Str :=
  (List.ofFn (reports i).1, List.ofFn (reports i).2)

/-- The chronological literal reply pairs of the honest attempts. -/
def rawAttemptReplies (reports : Fin d.attempts → d.AttemptOutcome) : List (Str × Str) :=
  (List.finRange d.attempts).map (cvqcPrivate15_localReply d reports)

theorem rawAttemptReplies_get (reports : Fin d.attempts → d.AttemptOutcome) (i : Fin d.attempts) :
    (rawAttemptReplies d reports).getD i.val ([], []) = (List.ofFn (reports i).1, List.ofFn (reports i).2) := by
  have hi : i.val < (rawAttemptReplies d reports).length := by
    simpa only [rawAttemptReplies, List.length_map, List.length_finRange] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  have hEntry : ((List.finRange d.attempts).map (cvqcPrivate15_localReply d reports))[i.val]'(by
    simpa only [List.length_map, List.length_finRange] using i.isLt) = cvqcPrivate15_localReply d reports i := by
    rw [List.getElem_map, List.getElem_finRange]
    exact congrArg (cvqcPrivate15_localReply d reports) (Fin.ext rfl)
  exact hEntry

private theorem cvqcPrivate15_pair_flatten {J : Type*} (l : List J) (read : J → Str × Str) :
    rspCompletedReplies (l.flatMap fun i => [(read i).1, (read i).2]) = l.map read := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, rspCompletedReplies, ih, List.map_cons]

/-- In the product coordinates, both literal reports go into exactly the
same private attempt record used by the original verifier. -/
theorem HonestRSPSchedule.sourcePaths_log (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (messages : ℕ → Str)
    (reports : Fin d.attempts → d.AttemptOutcome) :
    let raw := (pathTranscript (d.prover A) messages 0 (2 * d.attempts) (d.sourcePaths A reports)).map Prod.snd
    rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw =
      rspIndexedLog decode C₀ depth modes (fun i => rspAttemptCoinsAt S κ L bits i tape)
        (fun i => (rawAttemptReplies d reports).getD i ([], [])) d.attempts := by
  let path := d.sourcePaths A reports
  let raw := (pathTranscript (d.prover A) messages 0 (2 * d.attempts) path).map Prod.snd
  have hLen : raw.length = 2 * d.attempts := by simp [raw, pathTranscript_length]
  have hRaw : rspCompletedReplies raw = rawAttemptReplies d reports := by
    have hWords := d.sourcePath_transcript A messages reports 0 d.attempts (by omega)
    change (pathTranscript (d.prover A) messages 0 (2 * d.attempts) path) = _ at hWords
    unfold raw
    rw [hWords, List.map_flatMap]
    simp only [Nat.zero_add, List.map_cons, List.map_nil, Fin.eta]
    change rspCompletedReplies ((List.finRange d.attempts).flatMap fun i =>
      [(cvqcPrivate15_localReply d reports i).1, (cvqcPrivate15_localReply d reports i).2]) = _
    exact cvqcPrivate15_pair_flatten _ _
  change rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw = _
  rw [rspVerifierPrefixLog_eq_indexed, hRaw, hLen, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem cvqcPrivate15_outcome_pushforward {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    [DecidableEq K]
    (label : I → J → K) (weight : I → J → ℝ) (event : (I → K) → Bool) :
    (∑ a : I → J, if event (fun i => label i (a i)) then ∏ i, weight i (a i) else 0) =
      ∑ b : I → K, if event b then
        ∏ i, ∑ a : J, if label i a = b i then weight i a else 0 else 0 := by
  let indicator (b : I → K) (a : I → J) := if event b then ∏ i, (if label i (a i) = b i then weight i (a i) else 0) else 0
  have hRight (b : I → K) : (if event b then ∏ i, ∑ a : J, if label i a = b i then weight i a else 0 else 0) =
      ∑ a, indicator b a := by
    unfold indicator
    by_cases h : event b = true
    · simp only [if_pos h]
      exact Fintype.prod_sum _
    · simp only [if_neg h, Finset.sum_const_zero]
  simp_rw [hRight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let valid (i : I) := label i (a i)
  rw [Finset.sum_eq_single valid]
  · simp only [indicator, valid, if_true]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    have hf : label i (a i) ≠ b i := fun he => hi he.symm
    unfold indicator
    split
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_neg hf, zero_mul]
    · rfl
  · simp

def observedClass (C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : Fin d.attempts) (a : d.AttemptOutcome) : Fin 3 :=
  rspOutcomeClass C₀ depth modes decode coins (fun _ => (List.ofFn a.1, List.ofFn a.2)) i.val

private theorem cvqcPrivate15_localClass_eq (C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reports : Fin d.attempts → d.AttemptOutcome) (i : Fin d.attempts) :
    rspOutcomeClass C₀ depth modes decode coins (fun j => (rawAttemptReplies d reports).getD j ([], [])) i.val =
      observedClass d C₀ depth modes decode coins i (reports i) := by
  have hPair := rawAttemptReplies_get d reports i
  unfold observedClass rspOutcomeClass rspIndexedWin
  simp only [hPair]

/-- On a fixed private tape, the original rejection event for source counters
has the exact product law of the observed three-way local attempt events. -/
theorem HonestRSPSchedule.fixedTape_counter_rejection (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) :
    let messages := rspIndexedMessage S κ L bits C₀ depth modes tape
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    let N := d.attempts
    let omega := (22 + Real.sqrt 2) / 24
    let delta := rspScoreTolerance C₀ modes.length depth
    let localMass (i : Fin N) (b : Fin 3) :=
      ∑ a : d.AttemptOutcome, if observedClass d C₀ depth modes decode coins i a = b then
        bornWeight (d.attemptState messages (fun _ => a) i (zeroState d.attempt.n)) else 0
    runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape
      (fun log => !(rspAttemptChecks C₀ depth modes.length log))) (d.prover A) (2 * N) (some [true]) =
      ∑ b : Fin N → Fin 3, if delta * N < ∑ i, rspIdealDeficit omega (b i) ∨
          (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ) then ∏ i, localMass i (b i) else 0 := by
  let messages := rspIndexedMessage S κ L bits C₀ depth modes tape
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let N := d.attempts
  let omega := (22 + Real.sqrt 2) / 24
  let delta := rspScoreTolerance C₀ modes.length depth
  let check (log : RSPAttemptLog) := !(rspAttemptChecks C₀ depth modes.length log)
  let reject (b : Fin N → Fin 3) := decide (delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
    (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ))
  let label : Fin N → d.AttemptOutcome → Fin 3 := observedClass d C₀ depth modes decode coins
  let weight (i : Fin N) (a : d.AttemptOutcome) :=
    bornWeight (d.attemptState messages (fun _ => a) i (zeroState d.attempt.n))
  have hRounds : 2 * N ≤ 2 * rspAttemptCount C₀ modes.length depth := by rw [show N = _ from hAttempts]
  have hPaths := rspPrefixTapeParty_eq_paths S κ L bits C₀ depth r modes decode tape check (d.prover A) (2 * N) hRounds
  change runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape check) (d.prover A) (2 * N) (some [true]) =
    ∑ b : Fin N → Fin 3, if delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
      (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ) then
        ∏ i, ∑ a, if label i a = b i then weight i a else 0 else 0
  rw [hPaths]
  have hReject (b : Fin N → Fin 3) : (reject b = true) ↔ delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
      (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ) := by simp [reject]
  simp_rw [← hReject]
  refine Eq.trans ?_ (cvqcPrivate15_outcome_pushforward label weight reject)
  let expr (a : Path (d.prover A) 0 (2 * N)) : ℝ :=
    if check (rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape
      ((pathTranscript (d.prover A) messages 0 (2 * N) a).map Prod.snd)) then
      bornWeight (pathState (d.prover A) messages 0 (2 * N) a (zeroState (d.prover A).n)) else 0
  change (∑ a, expr a) = _
  rw [← (d.sourcePaths A).sum_comp expr]
  apply Finset.sum_congr rfl
  intro a _
  have hCheck := rspIndexedChecks_iff C₀ depth modes decode coins
    (fun i => (rawAttemptReplies d a).getD i ([], [])) N hCal
  have hClasses (i : Fin N) : rspOutcomeClass C₀ depth modes decode coins
      (fun j => (rawAttemptReplies d a).getD j ([], [])) i.val = label i (a i) :=
    cvqcPrivate15_localClass_eq d C₀ depth modes decode coins a i
  dsimp only at hCheck
  simp only [hClasses, ← hAttempts] at hCheck
  have hState : bornWeight (pathState (d.prover A) messages 0 (2 * N) (d.sourcePaths A a) (zeroState (d.prover A).n)) =
      ∏ i, weight i (a i) := d.sourcePaths_bornWeight A messages a
  unfold expr
  rw [d.sourcePaths_log A S κ L bits C₀ depth modes decode tape messages a, hState]
  have hReject' : (check (rspIndexedLog decode C₀ depth modes coins (fun i => (rawAttemptReplies d a).getD i ([], [])) N) = true) ↔
      (reject (fun i => label i (a i)) = true) := by
    rw [hReject]
    simp only [check, Bool.not_eq_true', ← Bool.not_eq_true, hCheck, not_and_or, not_le]
    exact or_comm
  exact if_congr hReject' rfl rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPreparationEnsemble


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval IndependentEnsembleHybrid
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem cvqcPrivate16_trace_rank_one_rows {I X : Type*} [Fintype I] [Fintype X] (φ : I → X → ℂ)
    (M : Matrix X X ℂ) :
    Matrix.trace (M * (Matrix.of fun u v => ∑ i, φ i u * star (φ i v))) = ∑ i, quad M (φ i) := by
  have hExpand (i : I) : quad M (φ i) = ∑ u : X, ∑ v : X, star (φ i u) * M u v * φ i v := by
    simp only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, hExpand]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem cvqcPrivate16_trace_reference_rows {n : ℕ} (ref : Fin 11 ↪ Fin n) (ψ : QState n)
    (M : Matrix (Qubits 9) (Qubits 9) ℂ) :
    referenceScore (referenceMarginal ref (Matrix.vecMulVec ψ (star ψ))) (liftBankMatrix M) =
      (∑ i : Qubits 2 × ({j : Fin n // j ∉ Set.range ref} → Bool),
        quad M (fun x => ψ ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (x, i.1), i.2)))).re := by
  rw [referenceScore_traceSourceAux]
  unfold referenceScore
  apply congrArg Complex.re
  have hD : traceSourceAux (referenceMarginal ref (Matrix.vecMulVec ψ (star ψ))) =
      Matrix.of (fun u v => ∑ i : Qubits 2 × ({j : Fin n // j ∉ Set.range ref} → Bool),
        ψ ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, i.1), i.2)) *
        star (ψ ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (v, i.1), i.2)))) := by
    ext u v
    simp only [traceSourceAux, referenceMarginal, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    rfl
  rw [hD, cvqcPrivate16_trace_rank_one_rows]

private def cvqcPrivate16_coinWeight (g e : ℕ) : ℝ := ((2 : ℝ) ^ g)⁻¹ * ((2 : ℝ) ^ e)⁻¹

private def cvqcPrivate16_coinAmplitude (g e : ℕ) : ℂ := (Real.sqrt (cvqcPrivate16_coinWeight g e) : ℂ)

private theorem cvqcPrivate16_coinAmplitude_sq (g e : ℕ) :
    star (cvqcPrivate16_coinAmplitude g e) * cvqcPrivate16_coinAmplitude g e = (cvqcPrivate16_coinWeight g e : ℂ) := by
  have hp : 0 ≤ cvqcPrivate16_coinWeight g e := mul_nonneg (by positivity) (by positivity)
  unfold cvqcPrivate16_coinAmplitude
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]

/-- The preparation ensemble takes the exact first response, decodes its
ciphertext, and retains all nine source coordinates. Traced-out qubits are
represented by their basis slices. -/
abbrev PreparationBranchAtLength {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (plaintextLength : ℕ) : Type :=
  Qubits (S.genCoins κ L) × Qubits (S.encCoins κ plaintextLength) ×
    Qubits first.outW.length × (Qubits 2 × ({j : Fin n // j ∉ Set.range ref} → Bool))

abbrev PreparationBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (x : Str) : Type := PreparationBranchAtLength S κ L first ref x.length

def sourcePreparationEnsemble {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (code x : Str) : Ensemble (Qubits 9) Str (PreparationBranch S κ L first ref x) :=
  let sk (b : PreparationBranch S κ L first ref x) := (S.gen κ L (List.ofFn b.1)).1
  let packet (b : PreparationBranch S κ L first ref x) :=
    tup [(S.gen κ L (List.ofFn b.1)).2, S.enc κ (sk b) x (List.ofFn b.2.1)]
  let state (b : PreparationBranch S κ L first ref x) :=
    project first.outW b.2.2.1 (runLayered first.circ (loadX first.inW (padEnc (packet b)) (zeroState n)))
  ⟨fun b => decodeFirstReply S (sk b) code (packet b) (List.ofFn b.2.2.1), fun b =>
    cvqcPrivate16_coinAmplitude (S.genCoins κ L) (S.encCoins κ x.length) •
      (fun y => state b ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (y, b.2.2.2.1), b.2.2.2.2)))⟩

/-- Every bounded test of the first preparation has exactly its physical
expectation on the finite classical-quantum ensemble. -/
theorem sourcePreparationEnsemble_evaluate {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (code x : Str) (test : Str → Matrix (Qubits 9) (Qubits 9) ℂ) :
    (sourcePreparationEnsemble S κ L first ref code x).evaluate test =
      firstPreparationEffectTest S κ L first ref code x (fun lab => liftBankMatrix (test lab)) := by
  let g := S.genCoins κ L
  let e := S.encCoins κ x.length
  let decode (a : Qubits g) (b : Qubits e) (c : Qubits first.outW.length) :=
    let key := S.gen κ L (List.ofFn a)
    let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b)]
    decodeFirstReply S key.1 code packet (List.ofFn c)
  let state (a : Qubits g) (b : Qubits e) (c : Qubits first.outW.length) :=
    let key := S.gen κ L (List.ofFn a)
    let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b)]
    project first.outW c (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n)))
  let E := wireSubsetBasisEquiv ref
  let branch (a : Qubits g) (b : Qubits e) (c : Qubits first.outW.length) :=
    ∑ i : Qubits 2 × ({j : Fin n // j ∉ Set.range ref} → Bool),
      quad (test (decode a b c)) (fun y => state a b c (E.symm (sourceAuxSplit.symm (y, i.1), i.2)))
  have hTrace (a : Qubits g) (b : Qubits e) (c : Qubits first.outW.length) :
      referenceScore (referenceMarginal ref (Matrix.vecMulVec (state a b c) (star (state a b c))))
        (liftBankMatrix (test (decode a b c))) = (branch a b c).re :=
    cvqcPrivate16_trace_reference_rows ref (state a b c) (test (decode a b c))
  have hLeft : (sourcePreparationEnsemble S κ L first ref code x).evaluate test =
      ((cvqcPrivate16_coinWeight g e : ℂ) * ∑ a : Qubits g, ∑ b : Qubits e, ∑ c : Qubits first.outW.length,
        branch a b c).re := by
    unfold Ensemble.evaluate sourcePreparationEnsemble
    apply congrArg Complex.re
    simp_rw [Fintype.sum_prod_type, quad_smul, cvqcPrivate16_coinAmplitude_sq, Finset.mul_sum]
    simp only [branch, Finset.mul_sum, Fintype.sum_prod_type, decode, state, E, g, e]
  rw [hLeft]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, cvqcPrivate16_coinWeight]
  change _ = ((2 : ℝ) ^ g)⁻¹ * ∑ a : Qubits g, ((2 : ℝ) ^ e)⁻¹ * ∑ b : Qubits e,
    ∑ c : Qubits first.outW.length,
      referenceScore (referenceMarginal ref (Matrix.vecMulVec (state a b c) (star (state a b c))))
        (liftBankMatrix (test (decode a b c)))
  simp_rw [hTrace, Finset.mul_sum, mul_assoc]

/-- Uniform labeled samples from the ideal nine-qubit source. -/
def idealPreparationEnsemble (w : Fin 9 → Axis) : Ensemble (Qubits 9) Str (Qubits 9) :=
  ⟨List.ofFn, fun a => cvqcPrivate16_coinAmplitude 9 0 • sourceBankAmplitude w a⟩

theorem idealPreparationEnsemble_vec (w : Fin 9 → Axis) (a : Qubits 9) :
    (idealPreparationEnsemble w).vec a = (Real.sqrt (((2 : ℝ) ^ 9)⁻¹) : ℂ) • sourceBankAmplitude w a := by
  simp [idealPreparationEnsemble, cvqcPrivate16_coinAmplitude, cvqcPrivate16_coinWeight]

theorem idealPreparationEnsemble_evaluate (w : Fin 9 → Axis) (test : Str → Matrix (Qubits 9) (Qubits 9) ℂ) :
    (idealPreparationEnsemble w).evaluate test = idealSourceBankExpectation w test := by
  unfold Ensemble.evaluate idealPreparationEnsemble
  simp only [quad_smul, cvqcPrivate16_coinAmplitude_sq, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hProb : (cvqcPrivate16_coinWeight 9 0 : ℂ) = (2 : ℂ)⁻¹ ^ 9 := by norm_num [cvqcPrivate16_coinWeight]
  rw [hProb, ← sourceBankAmplitude_density, referenceScore]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

theorem idealPreparationEnsemble_mass (w : Fin 9 → Axis) : (idealPreparationEnsemble w).mass = 1 := by
  rw [← (idealPreparationEnsemble w).mass_real]
  apply Complex.ofReal_injective.eq_iff.mpr
  rw [← (idealPreparationEnsemble w).evaluate_one, idealPreparationEnsemble_evaluate]
  unfold idealSourceBankExpectation
  simp only [referenceScore, Matrix.one_mul, Matrix.trace_smul, sourceBankState_trace, smul_eq_mul, mul_one]
  norm_num [Qubits, Fintype.card_fun]

private theorem cvqcPrivate16_referenceScore_one {n : ℕ} (ref : Fin 11 ↪ Fin n) (φ : QState n) :
    referenceScore (referenceMarginal ref (Matrix.vecMulVec φ (star φ))) 1 = bornWeight φ := by
  let e := wireSubsetBasisEquiv ref
  simp only [referenceScore, Matrix.one_mul, Matrix.trace, Matrix.diag, referenceMarginal, Matrix.of_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
  have hNorm (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  simp only [hNorm]
  unfold bornWeight
  exact (Fintype.sum_prod_type (fun p => ‖φ (e.symm p)‖ ^ 2)).symm.trans
    (e.symm.sum_comp (fun x : Qubits n => ‖φ x‖ ^ 2))

private theorem cvqcPrivate16_preparation_effect_one {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (code x : Str) : firstPreparationEffectTest S κ L first ref code x (fun _ => 1) = 1 := by
  let g := S.genCoins κ L
  let e := S.encCoins κ x.length
  let input (a : Qubits g) (b : Qubits e) :=
    let key := S.gen κ L (List.ofFn a)
    tup [key.2, S.enc κ key.1 x (List.ofFn b)]
  let ψ (a : Qubits g) (b : Qubits e) := runLayered first.circ (loadX first.inW (padEnc (input a b)) (zeroState n))
  change ((2 : ℝ) ^ g)⁻¹ * ∑ a : Qubits g, ((2 : ℝ) ^ e)⁻¹ * ∑ b : Qubits e,
    ∑ c : Qubits first.outW.length, referenceScore
      (referenceMarginal ref (Matrix.vecMulVec (project first.outW c (ψ a b)) (star (project first.outW c (ψ a b))))) 1 = 1
  have hSum (a : Qubits g) (b : Qubits e) :
      (∑ c : Qubits first.outW.length, bornWeight (project first.outW c (ψ a b))) = 1 := by
    rw [bornWeight_sum_project]
    change bornWeight (runLayered first.circ (loadX first.inW (padEnc (input a b)) (zeroState n))) = 1
    have hPreserve : bornWeight (runLayered first.circ (loadX first.inW (padEnc (input a b)) (zeroState n))) =
        bornWeight (loadX first.inW (padEnc (input a b)) (zeroState n)) := runLayered_preserves_born_weight ..
    rw [hPreserve, bornWeight_loadX, bornWeight_zeroState]
  have hNorm (k : ℕ) : ((2 : ℝ) ^ k)⁻¹ * ∑ _ : Qubits k, (1 : ℝ) = 1 := by simp [Fintype.card_fin]
  simp only [cvqcPrivate16_referenceScore_one, hSum, hNorm]

private def cvqcPrivate16_identityNine : Matrix (Qubits 9) (Qubits 9) ℂ :=
  (@Matrix.one (Qubits 9) ℂ (Classical.decEq _) _ _).one

private theorem cvqcPrivate16_identityNine_eq : cvqcPrivate16_identityNine = 1 := by
  have hChoose : Classical.decEq (Qubits 9) = (inferInstance : DecidableEq (Qubits 9)) := Subsingleton.elim _ _
  exact congrArg (fun d => (@Matrix.one (Qubits 9) ℂ d _ _).one) hChoose

theorem sourcePreparationEnsemble_mass {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (code x : Str) : (sourcePreparationEnsemble S κ L first ref code x).mass = 1 := by
  let e := sourcePreparationEnsemble S κ L first ref code x
  have hOne : liftBankMatrix (1 : Matrix (Qubits 9) (Qubits 9) ℂ) = 1 := by
    rw [liftBankMatrix, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hEval : e.evaluate (fun _ => cvqcPrivate16_identityNine) = 1 := by
    change (sourcePreparationEnsemble S κ L first ref code x).evaluate (fun _ => cvqcPrivate16_identityNine) = 1
    rw [sourcePreparationEnsemble_evaluate]
    simp only [cvqcPrivate16_identityNine_eq, hOne, cvqcPrivate16_preparation_effect_one]
  have hValue : e.evaluate (fun _ => cvqcPrivate16_identityNine) = e.mass.re := e.evaluate_one
  change e.mass = 1
  calc
    e.mass = (e.mass.re : ℂ) := e.mass_real.symm
    _ = (e.evaluate (fun _ => cvqcPrivate16_identityNine) : ℂ) := congrArg Complex.ofReal hValue.symm
    _ = 1 := by rw [hEval, Complex.ofReal_one]

/-- The physical source is within the QFHE source-preparation error for every
bounded test of the kept label and state. -/
theorem sourcePreparationEnsemble_correct {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (w : Fin 9 → Axis) (test : Str → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hTest : ∀ a, IndependentEnsembleHybrid.IsEffect (test a)) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let real := sourcePreparationEnsemble S κ L (attachedFirst A d questionCap)
      (attachedReference A d questionCap) sourceCircuit.code ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9))
    (idealPreparationEnsemble w).evaluate test - ε ≤ real.evaluate test ∧
      real.evaluate test ≤ (idealPreparationEnsemble w).evaluate test + 2 * ε := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let first := attachedFirst A d questionCap
  let ref : Fin 11 ↪ Fin (scheduleWidth A d questionCap) := attachedReference A d questionCap
  let x := (preparationQuestion 9 w).fixedCode (Question.frameWidth 9)
  let real := sourcePreparationEnsemble S κ L first ref sourceCircuit.code x
  change (idealPreparationEnsemble w).evaluate test - ε ≤ real.evaluate test ∧
    real.evaluate test ≤ (idealPreparationEnsemble w).evaluate test + 2 * ε
  rw [show real.evaluate test = _ from sourcePreparationEnsemble_evaluate S κ L first ref sourceCircuit.code x test,
    idealPreparationEnsemble_evaluate]
  refine sourcePhysicalBankTest_correct M κ L packetSize data gates reports hFit hPackets hCompiler σ ε hCorrect
    hDepth hSize w test (fun lab => ⟨(hTest lab).1, ?_⟩)
  have hPos : (cvqcPrivate16_identityNine - test lab).PosSemidef := (hTest lab).2
  rw [cvqcPrivate16_identityNine_eq] at hPos
  exact hPos

def prepCode (w : Fin 9 → Axis) : Str :=
  (preparationQuestion 9 w).fixedCode (Question.frameWidth 9)

theorem prepCode_length (w : Fin 9 → Axis) : (prepCode w).length = Question.frameWidth 9 :=
  (preparationQuestion 9 w).fixedCode_length _ ((preparationQuestion 9 w).code_fits_of_jointSize (by
    change 0 ≤ 3; decide))

/-- Use common branch coordinates for every requested axis pattern. -/
def framedPreparationEnsemble {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (w : Fin 9 → Axis) :
    Ensemble (Qubits 9) Str (PreparationBranchAtLength S κ L first ref (Question.frameWidth 9)) :=
  (sourcePreparationEnsemble S κ L first ref sourceCircuit.code (prepCode w)).reindex
    (Equiv.cast (congrArg (PreparationBranchAtLength S κ L first ref) (prepCode_length w).symm))

/-- The exact native first response, labeled by its contextual decryption
and restricted to one environment basis slice. -/
def sourcePreparationBranchData {n width : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (x : Str)
    (b : PreparationBranchAtLength S κ L first ref width) : Str × QState 9 :=
  let key := S.gen κ L (List.ofFn b.1)
  let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b.2.1)]
  let state := project first.outW b.2.2.1 (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n)))
  (decodeFirstReply S key.1 sourceCircuit.code packet (List.ofFn b.2.2.1),
    cvqcPrivate16_coinAmplitude (S.genCoins κ L) (S.encCoins κ width) •
      (fun u => state ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, b.2.2.2.1), b.2.2.2.2))))

/-- Reindexing the question width preserves the literal packet and branch data. -/
theorem sourcePreparationEnsemble_reindex_data {n width : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (x : Str) (h : x.length = width)
    (b : PreparationBranchAtLength S κ L first ref width) :
    let E := (sourcePreparationEnsemble S κ L first ref sourceCircuit.code x).reindex
      (Equiv.cast (congrArg (PreparationBranchAtLength S κ L first ref) h.symm))
    (E.label b, E.vec b) = sourcePreparationBranchData S κ L first ref x b := by
  subst width
  rfl

theorem sourcePreparationBranchData_amp {n width : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (x : Str)
    (b : PreparationBranchAtLength S κ L first ref width) :
    let key := S.gen κ L (List.ofFn b.1)
    let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b.2.1)]
    let state := project first.outW b.2.2.1 (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n)))
    (sourcePreparationBranchData S κ L first ref x b).2 =
      (Real.sqrt (((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ width)⁻¹) : ℂ) •
        (fun u => state ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, b.2.2.2.1), b.2.2.2.2))) := rfl

/-- Under any bounded collective test of the decoded preparation labels and
retained qubits, the physical preparations lose at most one QFHE error each. -/
theorem sourcePreparationSequence_correct {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (N : ℕ) (axes : Fin N → Fin 9 → Axis) (test : Power Str N → Matrix (Power (Qubits 9) N) (Power (Qubits 9) N) ℂ)
    (hTest : ∀ a, IndependentEnsembleHybrid.IsEffect (test a)) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let real := Ensemble.sequence N (fun i => framedPreparationEnsemble S κ L (attachedFirst A d questionCap)
      (attachedReference A d questionCap) (axes i))
    let ideal := Ensemble.sequence N (fun i => idealPreparationEnsemble (axes i))
    ideal.evaluate test - N * ε ≤ real.evaluate test := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let first := attachedFirst A d questionCap
  let ref : Fin 11 ↪ Fin (scheduleWidth A d questionCap) := attachedReference A d questionCap
  change (Ensemble.sequence N (fun i => idealPreparationEnsemble (axes i))).evaluate test - N * ε ≤
    (Ensemble.sequence N (fun i => framedPreparationEnsemble S κ L first ref (axes i))).evaluate test
  have hErr : (∑ _ : Fin N, ε) = N * ε := by simp [nsmul_eq_mul]
  rw [← hErr]
  apply sequence_replace_lower N _ _ (fun _ => ε) (fun i => idealPreparationEnsemble_mass (axes i))
  · intro i
    unfold framedPreparationEnsemble
    rw [Ensemble.reindex_mass, sourcePreparationEnsemble_mass]
  · intro i F hF
    have h := sourcePreparationEnsemble_correct M κ L packetSize data gates reports hFit hPackets hCompiler σ ε
      hCorrect hDepth hSize (axes i) F hF
    unfold framedPreparationEnsemble
    rw [Ensemble.reindex_evaluate]
    exact h.1
  · exact hTest

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagSelection


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

private theorem cvqcPrivate17_list_getElem_of_eq {X : Type} {l q : List X}
    (e : l = q) (i : ℕ) (hi : i < l.length) (hq : i < q.length) : l[i] = q[i] := by
  subst q
  rfl

theorem rspKeptIndices_congr (choose other : ℕ → Bool) (K N : ℕ)
    (h : ∀ i < N, choose i = other i) :
    rspKeptIndices choose K N = rspKeptIndices other K N := by
  unfold rspKeptIndices
  exact congrArg (fun rows : List ℕ => rows.take K) (List.filter_congr fun i hi => h i (List.mem_range.mp hi))

/-- A selected attempt is a preparation. Its rank is the exact retained
count at that point, which determines the computation basis request. -/
theorem rspKeptIndices_rank (choose : ℕ → Bool) (K N i : ℕ)
    (hi : i < (rspKeptIndices choose K N).length) :
    let j := (rspKeptIndices choose K N)[i]
    j < N ∧ choose j = true ∧ (rspKeptIndices choose K j).length = i := by
  induction N with
  | zero => simp [rspKeptIndices] at hi
  | succ n ih =>
    let l := rspKeptIndices choose K n
    let add := choose n && decide (l.length < K)
    have hStep : rspKeptIndices choose K (n + 1) = if add then l ++ [n] else l :=
      rspKeptIndices_succ choose K n
    change _ ∧ _ ∧ _
    cases h : add
    · have hList : rspKeptIndices choose K (n + 1) = l := by
        simpa only [h, Bool.false_eq_true, if_false] using hStep
      have hBound : i < l.length := hList ▸ hi
      have hIdx : (rspKeptIndices choose K (n + 1))[i] = l[i] := by
        exact cvqcPrivate17_list_getElem_of_eq hList i hi hBound
      rw [hIdx]
      have hh := ih hBound
      exact ⟨hh.1.trans (Nat.lt_succ_self n), hh.2⟩
    · have hTrue : choose n = true := (Bool.and_eq_true_iff.mp h).1
      have hList : rspKeptIndices choose K (n + 1) = l ++ [n] := by simpa only [h, if_true] using hStep
      have hBound : i < (l ++ [n]).length := hList ▸ hi
      have hIdx : (rspKeptIndices choose K (n + 1))[i] = (l ++ [n])[i] := by
        exact cvqcPrivate17_list_getElem_of_eq hList i hi hBound
      rw [hIdx]
      by_cases hBefore : i < l.length
      · rw [List.getElem_append_left hBefore]
        have hh := ih hBefore
        exact ⟨hh.1.trans (Nat.lt_succ_self n), hh.2⟩
      · have hEq : i = l.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hBound; omega
        rw [List.getElem_append_right (by omega), List.getElem_singleton]
        exact ⟨Nat.lt_succ_self n, hTrue, hEq.symm⟩

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The indexed transcript log preserves valid distinct physical banks,
regardless of the contents of any measured reply. -/
theorem rspIndexedLog_retained_banks (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (N : ℕ) :
    let log := rspIndexedLog decode C₀ depth modes coins replies N
    (∀ p ∈ log.retained, p.attempt < log.attempts) ∧ (log.retained.map RSPRetainedPreparation.attempt).Nodup := by
  let choose := rspIndexedChoice C₀ modes.length depth coins
  let selected := rspKeptIndices choose modes.length N
  let read := rspIndexedRetained decode C₀ depth modes coins replies
  have hRead (i : ℕ) : (read i).attempt = i := rfl
  change (∀ p ∈ (selected.map read).reverse, p.attempt < N) ∧
    ((selected.map read).reverse.map RSPRetainedPreparation.attempt).Nodup
  constructor
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
    have hBound := List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hi)).1
    exact hBound
  · have hMap : RSPRetainedPreparation.attempt ∘ read = id := funext hRead
    simp only [List.map_reverse, List.nodup_reverse, List.map_map, hMap, List.map_id, selected, rspKeptIndices]
    exact ((List.nodup_range).filter choose).take

/-- The chronological row in the original private log consists of the
indexed preparation data from exactly the chosen attempt order. -/
theorem rspIndexedLog_keptRow {r : ℕ} [NeZero r] (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (N : ℕ)
    (hKeep : r * r ≤ (rspIndexedLog decode C₀ depth modes coins replies N).retained.length)
    (v : RSPTagVertex r) :
    let choose := rspIndexedChoice C₀ modes.length depth coins
    let selected := rspKeptIndices choose modes.length N
    let rank := rspTagVertexOrder r v
    let attempt := selected[rank.val]'(by
      apply rank.isLt.trans_le
      simpa only [rspIndexedLog, List.length_reverse, List.length_map] using hKeep)
    let axes := rspPreparationAxes (modes.getD rank.val .computational)
      (bitsEquivFin 2 (coins attempt).equatorial) (sampleRSPTagAxes bits (coins attempt).tags)
    let lab := rspAttemptDecode decode (.prepare axes) (coins attempt) (replies attempt).1
    rspIndexedRequest C₀ depth modes coins attempt = .prepare axes ∧
      keptAtTagVertex r (rspIndexedLog decode C₀ depth modes coins replies N) hKeep v =
        ⟨attempt, axes, fun j => lab.getD j.val false⟩ := by
  let choose := rspIndexedChoice C₀ modes.length depth coins
  let selected := rspKeptIndices choose modes.length N
  let rank := rspTagVertexOrder r v
  have hLen : rank.val < selected.length := rank.isLt.trans_le
    (by simpa only [rspIndexedLog, List.length_reverse, List.length_map] using hKeep)
  let attempt := selected[rank.val]
  let axes := rspPreparationAxes (modes.getD rank.val .computational)
      (bitsEquivFin 2 (coins attempt).equatorial) (sampleRSPTagAxes bits (coins attempt).tags)
  let lab := rspAttemptDecode decode (.prepare axes) (coins attempt) (replies attempt).1
  have hRank : attempt < N ∧ choose attempt = true ∧
      (rspKeptIndices choose modes.length attempt).length = rank.val :=
    rspKeptIndices_rank choose modes.length N rank.val hLen
  have hReq : rspIndexedRequest C₀ depth modes coins attempt = .prepare axes := by
    have hc : rspChoosePreparation C₀ modes.length depth (coins attempt).keep = true := hRank.2.1
    unfold rspIndexedRequest rspAttemptRequestAtCount
    rw [if_pos hc]
    change RSPAttemptRequest.prepare
      (rspPreparationAxes (modes.getD (rspKeptIndices choose modes.length attempt).length .computational)
        (bitsEquivFin 2 (coins attempt).equatorial) (sampleRSPTagAxes bits (coins attempt).tags)) = _
    rw [hRank.2.2]
  change _ ∧ keptAtTagVertex r (rspIndexedLog decode C₀ depth modes coins replies N) hKeep v =
      ⟨attempt, axes, fun j => lab.getD j.val false⟩
  refine ⟨hReq, ?_⟩
  unfold keptAtTagVertex
  simp only [rspIndexedLog, List.get_eq_getElem, List.reverse_reverse, List.getElem_map]
  change rspIndexedRetained decode C₀ depth modes coins replies attempt = _
  unfold rspIndexedRetained
  rw [hReq]

/-- Retained physical addresses are fixed by the keep coins, even when
their decoded labels and the other outcomes of the prefix change. -/
theorem rspIndexedTagChosen_congr {r : ℕ} [NeZero r] (C₀ depth N : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins other : ℕ → RSPAttemptCoins S κ L bits) (replies otherReplies : ℕ → Str × Str)
    (hChoice : ∀ i < N, rspIndexedChoice C₀ modes.length depth coins i = rspIndexedChoice C₀ modes.length depth other i)
    (hKeep : r * r ≤ (rspIndexedLog decode C₀ depth modes coins replies N).retained.length)
    (hOther : r * r ≤ (rspIndexedLog decode C₀ depth modes other otherReplies N).retained.length) :
    let l := rspIndexedLog decode C₀ depth modes coins replies N
    let o := rspIndexedLog decode C₀ depth modes other otherReplies N
    let hl := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
    let ho := rspIndexedLog_retained_banks C₀ depth modes decode other otherReplies N
    rspTagChosenAttempts r l hKeep hl.1 hl.2 = rspTagChosenAttempts r o hOther ho.1 ho.2 := by
  let l := rspIndexedLog decode C₀ depth modes coins replies N
  let o := rspIndexedLog decode C₀ depth modes other otherReplies N
  let left := rspKeptIndices (rspIndexedChoice C₀ modes.length depth coins) modes.length N
  let right := rspKeptIndices (rspIndexedChoice C₀ modes.length depth other) modes.length N
  have hLists : left = right := rspKeptIndices_congr _ _ _ _ hChoice
  dsimp only
  apply Function.Embedding.ext
  intro v
  apply Fin.ext
  change (keptAtTagVertex r l hKeep v).attempt = (keptAtTagVertex r o hOther v).attempt
  have hRowL := congrArg RSPRetainedPreparation.attempt
    (rspIndexedLog_keptRow C₀ depth modes decode coins replies N hKeep v).2
  have hRowR := congrArg RSPRetainedPreparation.attempt
    (rspIndexedLog_keptRow C₀ depth modes decode other otherReplies N hOther v).2
  rw [hRowL, hRowR]
  let i := (rspTagVertexOrder r v).val
  have hL : i < left.length := (rspTagVertexOrder r v).isLt.trans_le
    (by simpa only [rspIndexedLog, List.length_reverse, List.length_map] using hKeep)
  have hR : i < right.length := hLists ▸ hL
  change left[i]'hL = right[i]'hR
  exact cvqcPrivate17_list_getElem_of_eq hLists i hL hR

/-- Resampling a preparation packet's cryptographic coins and report cannot
change the source counters. Test rows keep their complete observed packet. -/
theorem rspIndexedChecks_eq_of_tests (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins other : ℕ → RSPAttemptCoins S κ L bits)
    (replies otherReplies : ℕ → Str × Str) (N : ℕ)
    (hChoice : ∀ i < N, rspIndexedChoice C₀ modes.length depth coins i = rspIndexedChoice C₀ modes.length depth other i)
    (hTest : ∀ i < N, rspIndexedChoice C₀ modes.length depth coins i = false →
      coins i = other i ∧ replies i = otherReplies i)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) :
    rspAttemptChecks C₀ depth modes.length (rspIndexedLog decode C₀ depth modes coins replies N) =
      rspAttemptChecks C₀ depth modes.length (rspIndexedLog decode C₀ depth modes other otherReplies N) := by
  have hClass (i : Fin N) : NativeMeasurement.rspOutcomeClass C₀ depth modes decode coins replies i.val =
      NativeMeasurement.rspOutcomeClass C₀ depth modes decode other otherReplies i.val := by
    unfold NativeMeasurement.rspOutcomeClass
    rw [← hChoice i.val i.isLt]
    cases h : rspIndexedChoice C₀ modes.length depth coins i.val
    · obtain ⟨hC, hR⟩ := hTest i.val i.isLt h
      have hc : rspChoosePreparation C₀ modes.length depth (coins i.val).keep = false := h
      have ho := hc
      rw [hC] at ho
      simp only [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, ho,
        Bool.false_eq_true, if_false, hC, hR]
    · rfl
  apply Bool.eq_iff_iff.mpr
  have hL := NativeMeasurement.rspIndexedChecks_iff C₀ depth modes decode coins replies N hCal
  have hR := NativeMeasurement.rspIndexedChecks_iff C₀ depth modes decode other otherReplies N hCal
  dsimp only at hL hR
  rw [hL, hR]
  simp only [hClass]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPAttemptCoinSplit


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private abbrev cvqcPrivate18_RSPAttemptCoinFields (S : QFHEScheme) (κ L bits : ℕ) :=
  ((((Qubits bits × Qubits (bits + 120)) × Qubits (tagSampleBits bits)) × Qubits 2) ×
    Qubits (S.genCoins κ L)) × Qubits (S.encCoins κ (Question.frameWidth 9))

private def cvqcPrivate18_splitCoins (S : QFHEScheme) (κ L bits : ℕ) :
    Qubits (rspAttemptCoinWidth S κ L bits) ≃ cvqcPrivate18_RSPAttemptCoinFields S κ L bits :=
  (qubitsAppendEquiv _ _).trans (((qubitsAppendEquiv _ _).trans
    (((qubitsAppendEquiv _ _).trans (((qubitsAppendEquiv _ _).trans
      ((qubitsAppendEquiv _ _).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))).prodCongr
      (Equiv.refl _))).prodCongr (Equiv.refl _))

private def cvqcPrivate18_fieldsToCoins {S : QFHEScheme} {κ L bits : ℕ} :
    cvqcPrivate18_RSPAttemptCoinFields S κ L bits → RSPAttemptCoins S κ L bits
  | (((((keep, test), tags), equatorial), keygen), encrypt) =>
    ⟨keep, test, tags, equatorial, keygen, encrypt⟩

private theorem cvqcPrivate18_fieldsToCoins_split (S : QFHEScheme) (κ L bits : ℕ)
    (tape : Qubits (rspAttemptCoinWidth S κ L bits)) :
    cvqcPrivate18_fieldsToCoins (cvqcPrivate18_splitCoins S κ L bits tape) = rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape) := by
  apply RSPAttemptCoins.ext
  all_goals
    funext i
    simp only [rspAttemptCoinsAt, Nat.zero_mul, zero_add]
  all_goals
    first
    | change _ = (List.ofFn tape).getD (0 + i.val) false
    | change _ = (List.ofFn tape).getD (bits + i.val) false
    | change _ = (List.ofFn tape).getD (bits + (bits + 120) + i.val) false
    | change _ = (List.ofFn tape).getD (bits + (bits + 120) + tagSampleBits bits + i.val) false
    | change _ = (List.ofFn tape).getD (bits + (bits + 120) + tagSampleBits bits + 2 + i.val) false
    | change _ = (List.ofFn tape).getD (bits + (bits + 120) + tagSampleBits bits + 2 + S.genCoins κ L + i.val) false
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; unfold rspAttemptCoinWidth; omega), List.getElem_ofFn]
    first | rfl | exact congrArg tape (Fin.ext (by simp))

private abbrev cvqcPrivate18_RightFields (S : QFHEScheme) (κ L bits : ℕ) :=
  Qubits bits × Qubits (bits + 120) × Qubits (tagSampleBits bits) × Qubits 2 ×
    Qubits (S.genCoins κ L) × Qubits (S.encCoins κ (Question.frameWidth 9))

private def cvqcPrivate18_reassociateFields (S : QFHEScheme) (κ L bits : ℕ) :
    cvqcPrivate18_RightFields S κ L bits ≃ cvqcPrivate18_RSPAttemptCoinFields S κ L bits where
  toFun
    | (keep, test, tags, equatorial, keygen, encrypt) =>
      (((((keep, test), tags), equatorial), keygen), encrypt)
  invFun
    | (((((keep, test), tags), equatorial), keygen), encrypt) =>
      (keep, test, tags, equatorial, keygen, encrypt)
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩; rfl

/-- The seed fields that determine scheduling, test questions and axes. -/
abbrev RSPAttemptSetupCoins (bits : ℕ) :=
  ((Qubits bits × Qubits (bits + 120)) × Qubits (tagSampleBits bits)) × Qubits 2

/-- The two independent cryptographic seed fields. -/
abbrev RSPAttemptCipherCoins (S : QFHEScheme) (κ L : ℕ) :=
  Qubits (S.genCoins κ L) × Qubits (S.encCoins κ (Question.frameWidth 9))

def rspAttemptCoinsFromSections {S : QFHEScheme} {κ L bits : ℕ}
    (setup : RSPAttemptSetupCoins bits) (cipher : RSPAttemptCipherCoins S κ L) : RSPAttemptCoins S κ L bits :=
  ⟨setup.1.1.1, setup.1.1.2, setup.1.2, setup.2, cipher.1, cipher.2⟩

def rspAttemptCoinSections (S : QFHEScheme) (κ L bits : ℕ) :
    Qubits (rspAttemptCoinWidth S κ L bits) ≃ RSPAttemptSetupCoins bits × RSPAttemptCipherCoins S κ L :=
  (cvqcPrivate18_splitCoins S κ L bits).trans (Equiv.prodAssoc _ _ _)

theorem rspAttemptCoinSections_parse (S : QFHEScheme) (κ L bits : ℕ)
    (tape : Qubits (rspAttemptCoinWidth S κ L bits)) :
    rspAttemptCoinsFromSections (rspAttemptCoinSections S κ L bits tape).1 (rspAttemptCoinSections S κ L bits tape).2 =
      rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape) :=
  cvqcPrivate18_fieldsToCoins_split S κ L bits tape

private def cvqcPrivate18_sectionArraySplit {N : ℕ} {X Y : Type} :
    (Fin N → X × Y) ≃ (Fin N → X) × (Fin N → Y) where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun z i := (z.1 i, z.2 i)
  left_inv z := by funext i; rfl
  right_inv z := by rcases z with ⟨_, _⟩; rfl

/-- The original random tape separates into independent setup and
cryptographic arrays while preserving the exact indexed parser. -/
def rspCoinTapeSections (S : QFHEScheme) (κ L bits N : ℕ) :
    Qubits (N * rspAttemptCoinWidth S κ L bits) ≃
      (Fin N → RSPAttemptSetupCoins bits) × (Fin N → RSPAttemptCipherCoins S κ L) :=
  (rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits)).trans
    ((Equiv.arrowCongr (Equiv.refl _) (rspAttemptCoinSections S κ L bits)).trans cvqcPrivate18_sectionArraySplit)

theorem rspCoinTapeSections_parse (S : QFHEScheme) (κ L bits N : ℕ)
    (tape : Qubits (N * rspAttemptCoinWidth S κ L bits)) (i : Fin N) :
    rspAttemptCoinsFromSections ((rspCoinTapeSections S κ L bits N tape).1 i)
      ((rspCoinTapeSections S κ L bits N tape).2 i) =
      rspAttemptCoinsAt S κ L bits i.val (List.ofFn tape) := by
  change rspAttemptCoinsFromSections
    (rspAttemptCoinSections S κ L bits (rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits) tape i)).1
    (rspAttemptCoinSections S κ L bits (rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits) tape i)).2 = _
  rw [rspAttemptCoinSections_parse, rspAttemptCoinsAt_block S κ L bits N tape i]

/-- The six parsed coin fields of an attempt under a uniform block of
bits are independent and uniform, in the order used by the verifier. -/
theorem rspAttemptCoinBlock_sum (S : QFHEScheme) (κ L bits : ℕ) (f : RSPAttemptCoins S κ L bits → ℝ) :
    (∑ tape : Qubits (rspAttemptCoinWidth S κ L bits), f (rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape))) =
      ∑ keep : Qubits bits, ∑ test : Qubits (bits + 120), ∑ tags : Qubits (tagSampleBits bits),
        ∑ equatorial : Qubits 2, ∑ keygen : Qubits (S.genCoins κ L),
          ∑ encrypt : Qubits (S.encCoins κ (Question.frameWidth 9)),
            f ⟨keep, test, tags, equatorial, keygen, encrypt⟩ := by
  simp_rw [← cvqcPrivate18_fieldsToCoins_split]
  let eval (fields : cvqcPrivate18_RSPAttemptCoinFields S κ L bits) := f (cvqcPrivate18_fieldsToCoins fields)
  calc
    _ = ∑ fields, eval fields := (cvqcPrivate18_splitCoins S κ L bits).sum_comp eval
    _ = ∑ fields : cvqcPrivate18_RightFields S κ L bits, eval (cvqcPrivate18_reassociateFields S κ L bits fields) :=
      ((cvqcPrivate18_reassociateFields S κ L bits).sum_comp eval).symm
    _ = _ := by simp only [Fintype.sum_prod_type, eval, cvqcPrivate18_reassociateFields, Equiv.coe_fn_mk, cvqcPrivate18_fieldsToCoins]

/-- Average a real-valued observable over a fixed width of independent fair bits. -/
noncomputable def rspFairAverage {width : ℕ} (f : Qubits width → ℝ) : ℝ :=
  ((2 : ℝ) ^ width)⁻¹ * ∑ x, f x

/-- Reindex an entire private-tape expectation into setup and encryption
arrays, preserving the uniform normalization. -/
theorem rspFairAverage_tapeSections (S : QFHEScheme) (κ L bits N : ℕ)
    (f : (Fin N → RSPAttemptSetupCoins bits) → (Fin N → RSPAttemptCipherCoins S κ L) → ℝ) :
    rspFairAverage (fun tape =>
      f (rspCoinTapeSections S κ L bits N tape).1 (rspCoinTapeSections S κ L bits N tape).2) =
      ((2 : ℝ) ^ (N * rspAttemptCoinWidth S κ L bits))⁻¹ *
        ∑ setup : Fin N → RSPAttemptSetupCoins bits, ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L, f setup cipher := by
  unfold rspFairAverage
  congr 1
  exact ((rspCoinTapeSections S κ L bits N).sum_comp (fun s => f s.1 s.2)).trans (Fintype.sum_prod_type _)

/-- A fixed multiplicative bound after averaging cryptographic choices
holds also after averaging the independent public-layout coins. -/
theorem rspFairAverage_tape_lower (S : QFHEScheme) (κ L bits N : ℕ) (c : ℝ)
    (f g : (Fin N → RSPAttemptSetupCoins bits) → (Fin N → RSPAttemptCipherCoins S κ L) → ℝ)
    (h : ∀ setup, c * (∑ cipher, f setup cipher) ≤ ∑ cipher, g setup cipher) :
    c * rspFairAverage (fun tape =>
      f (rspCoinTapeSections S κ L bits N tape).1 (rspCoinTapeSections S κ L bits N tape).2) ≤
      rspFairAverage (fun tape =>
        g (rspCoinTapeSections S κ L bits N tape).1 (rspCoinTapeSections S κ L bits N tape).2) := by
  rw [rspFairAverage_tapeSections, rspFairAverage_tapeSections]
  rw [← mul_assoc, mul_comm c, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun setup _ => h setup

@[simp] theorem rspFairAverage_const (width : ℕ) (a : ℝ) :
    rspFairAverage (fun _ : Qubits width => a) = a := by
  simp only [rspFairAverage, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity), one_mul]

theorem rspFairAverage_add {w : ℕ} (f g : Qubits w → ℝ) :
    rspFairAverage (fun a => f a + g a) = rspFairAverage f + rspFairAverage g := by
  simp only [rspFairAverage, Finset.sum_add_distrib, mul_add]

theorem rspFairAverage_sub {w : ℕ} (f g : Qubits w → ℝ) :
    rspFairAverage (fun a => f a - g a) = rspFairAverage f - rspFairAverage g := by
  simp only [rspFairAverage, Finset.sum_sub_distrib, mul_sub]

theorem rspFairAverage_mul_right {w : ℕ} (f : Qubits w → ℝ) (a : ℝ) :
    rspFairAverage (fun x => f x * a) = rspFairAverage f * a := by
  simp only [rspFairAverage, Finset.sum_mul, mul_assoc]

/-- Independent uniform fields, including fields that are not used by a
particular branch of the source attempt. -/
theorem rspAttemptCoinBlock_average (S : QFHEScheme) (κ L bits : ℕ) (f : RSPAttemptCoins S κ L bits → ℝ) :
    rspFairAverage (fun tape : Qubits (rspAttemptCoinWidth S κ L bits) => f (rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape))) =
      rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun tags =>
        rspFairAverage fun equatorial => rspFairAverage fun keygen => rspFairAverage fun encrypt =>
          f ⟨keep, test, tags, equatorial, keygen, encrypt⟩ := by
  unfold rspFairAverage
  rw [rspAttemptCoinBlock_sum]
  simp only [rspAttemptCoinWidth, pow_add, mul_inv_rev, ← Finset.mul_sum, mul_assoc, mul_left_comm]

theorem rspFairAverage_product {N w : ℕ} (f : Fin N → Qubits w → ℝ) :
    rspFairAverage (fun tape => ∏ i, f i (rspCoinTapeBlocks N w tape i)) = ∏ i, rspFairAverage (f i) := by
  rw [rspFairAverage, rspCoinTapeBlocks_sum, Nat.mul_comm N w, pow_mul, ← inv_pow]
  simp only [rspFairAverage, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end QSampVerif.HNTest

end


