-- Prove2me | Definitions.hex_1f.hex_9a.Def_CVQC_StatePreparation_9523ccd997
-- name    : CVQC_StatePreparation_9523ccd997
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:21:06.486703+00:00
-- url     : https://prove2.me/theorems/1f9a8076-6346-5db3-9bfc-6b335fd389e4
-- title:
--   Source Tape Slices
-- statement:
--   - **Source Tape Slices.** Allocate each chronological source attempt its own physical tape slice, whose width is the size of its actual local workspace.
--   - **Source Attempt Array Equiv.** An indexed table of the original native raw replies is exactly one chronological attempt path. The correspondence includes empty steps.
--   - **Source Literal Path Array.** The whole real live-core chronology is the finite sum over the literal independent cipher tapes and original two-reply outcome arrays. The setup array is shared with the fixed keep windows.
--   - **Source Tape Attempt Layout.** The local attempt uses the original two reply sizes, one label row, one active selector, and the actual native formatter workspace.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceTapeSlices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeSlices.lean), [Lem_QSampVerif_NativeSourceAttemptArrayEquiv](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceAttemptArrayEquiv.lean), [Lem_QSampVerif_NativeSourceLiteralPathArray](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLiteralPathArray.lean), [Lem_QSampVerif_NativeSourceTapeAttemptLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeAttemptLayout.lean), [Lem_QSampVerif_NativeSourceTapeFormattedAttempt](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeFormattedAttempt.lean), [Lem_QSampVerif_NativeSourceTapeReentry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeReentry.lean), [Lem_QSampVerif_RSPNativeMarkedPriorHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedPriorHistory.lean), [Lem_QSampVerif_RSPSourceSetupSeparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPSourceSetupSeparation.lean), [Lem_QSampVerif_NativeSourceIndexedAttemptPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceIndexedAttemptPath.lean), [Lem_QSampVerif_NativeSourceTapeCanonicalAttempt](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeCanonicalAttempt.lean), [Lem_QSampVerif_NativeSourceTapeOrderedPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeOrderedPlacement.lean), [Lem_QSampVerif_NativeSourceTapeRetainedWord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeRetainedWord.lean), [Lem_QSampVerif_NativeSourceTapeSecurity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeSecurity.lean), [Lem_QSampVerif_NativeSourceAttemptPathLogs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceAttemptPathLogs.lean), [Lem_QSampVerif_NativeSourceComplexTimeline](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceComplexTimeline.lean), [Lem_QSampVerif_NativeSourceTapeLocalAttempt](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeLocalAttempt.lean), [Lem_QSampVerif_NativeSourceTapePhaseContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapePhaseContinuation.lean), [Lem_QSampVerif_NativeSourceTapePhaseReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapePhaseReply.lean), [Lem_QSampVerif_NativeSourceTapeSubexponential](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeSubexponential.lean), [Lem_QSampVerif_NativeSourceFixedCipherAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFixedCipherAverage.lean), [Lem_QSampVerif_NativeSourceHistoryReality](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceHistoryReality.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeSlices.lean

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

import Definitions.hex_cf.hex_07.Def_CVQC_StatePreparation_6ed65f16c2
import Definitions.hex_aa.hex_1b.Def_CVQC_StatePreparation_e7f53342f9
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_a9.hex_42.Def_CVQC_StatePreparation_5ca6de3dab
import Definitions.hex_0a.hex_48.Def_CVQC_StatePreparation_63e1b17c21
import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_1e.hex_90.Def_CVQC_StatePreparation_292ddfb37f
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_4e.hex_d2.Def_CVQC_StatePreparation_5313239582
import Definitions.hex_43.hex_27.Def_CVQC_QuantumCircuits_69a35964f8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeSlices


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Allocate each chronological source attempt its own physical tape
slice, whose width is the size of its actual local workspace. -/
abbrev NativeSourceTapeCells {N : ℕ} (width : Fin N → ℕ) := Σ i : Fin N, Fin (width i)

noncomputable def nativeSourceTapeSlice {N : ℕ} (width : Fin N → ℕ) (i : Fin N) :
    Fin (width i) ↪ Fin (Fintype.card (NativeSourceTapeCells width)) where
  toFun q := Fintype.equivFin (NativeSourceTapeCells width) ⟨i,q⟩
  inj' := by
    intro a b h
    have he := (Fintype.equivFin (NativeSourceTapeCells width)).injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

theorem nativeSourceTapeSlices_width {N : ℕ} (width : Fin N → ℕ) :
    Fintype.card (NativeSourceTapeCells width) = ∑ i : Fin N, width i := by
  simp only [NativeSourceTapeCells,Fintype.card_sigma,Fintype.card_fin]

theorem nativeSourceTapeSlice_off {N : ℕ} (width : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j)
    (k : Fin (width i)) :
    nativeSourceTapeSlice width i k ∉ Set.range (nativeSourceTapeSlice width j) := by
  rintro ⟨r,h⟩
  have he : (⟨j,r⟩ : NativeSourceTapeCells width) = ⟨i,k⟩ :=
    (Fintype.equivFin (NativeSourceTapeCells width)).injective h
  exact hij (congrArg Sigma.fst he).symm

/-- Prepare each chronological scratch block with its own fixed advice
and active selector, before any of the original responses runs. -/
noncomputable def nativeSourceTapeSeed {N : ℕ} (width : Fin N → ℕ) (seed : ∀ i, Qubits (width i)) :
    Qubits (Fintype.card (NativeSourceTapeCells width)) :=
  fun q => let cell := (Fintype.equivFin (NativeSourceTapeCells width)).symm q; seed cell.1 cell.2

theorem nativeSourceTapeSeed_slice {N : ℕ} (width : Fin N → ℕ) (seed : ∀ i, Qubits (width i)) (i : Fin N) :
    nativeSourceTapeSeed width seed ∘ nativeSourceTapeSlice width i = seed i := by
  funext j
  let e := Fintype.equivFin (NativeSourceTapeCells width)
  let cell : NativeSourceTapeCells width := ⟨i,j⟩
  change seed (e.symm (e cell)).1 (e.symm (e cell)).2 = seed i j
  rw [Equiv.symm_apply_apply]

/-- Later source or terminal stages preserve every previously placed
guard and raw record outside their allocated tape blocks. -/
theorem nativeSourceTapePlacedStage_cross_guard {n m N : ℕ} (width : Fin N → ℕ) {i j : Fin N}
    (hij : i ≠ j) (data : Fin n ↪ Fin m) (C : Layered (n+width j)) (read : Qubits (width i) → Bool) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let dst := nativeSourceTapeSlice width j
    let src := nativeSourceTapeSlice width i
    let G := Steane.embedCircuit (nativeSourceTapeSlicePlacement m dst)
      (Steane.embedCircuit (sourceTapeChartPlacement data (width j)) C)
    ∀ l ∈ G, ∀ g ∈ l, ∀ k, historyMixingWire g = some k →
      ∀ x b, read ((Function.update x k b ∘ packetWire m tape) ∘ src) = read ((x ∘ packetWire m tape) ∘ src) := by
  intro tape dst src G l hl g hg k hk x b
  apply congrArg read
  funext t
  apply Function.update_of_ne
  intro he
  have hOff : src t ∉ Set.range dst := nativeSourceTapeSlice_off width hij t
  exact nativeSourceTapePlacedStage_preserves_unallocated data dst C (src t) hOff l hl g hg (he ▸ hk)

/-- The final tape holds the branch selected at each physical call. -/
noncomputable def nativeSourceTapeFold {tape : ℕ} (initial : Qubits tape) :
    (N : ℕ) → (width : Fin N → ℕ) → (∀ i, Fin (width i) ↪ Fin tape) →
    (∀ i, Qubits (width i)) → Qubits tape
  | 0,_,_,_ => initial
  | N+1,width,slot,out =>
    Steane.replaceBits (slot (Fin.last N))
      (nativeSourceTapeFold initial N (fun i => width i.castSucc) (fun i => slot i.castSucc)
        (fun i => out i.castSucc))
      (out (Fin.last N))

theorem nativeSourceTapeFold_slice {tape N : ℕ} (initial : Qubits tape) (width : Fin N → ℕ)
    (slot : ∀ i, Fin (width i) ↪ Fin tape) (out : ∀ i, Qubits (width i))
    (hDisjoint : ∀ i j, i ≠ j → ∀ k, slot i k ∉ Set.range (slot j)) (i : Fin N) :
    nativeSourceTapeFold initial N width slot out ∘ slot i = out i := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    refine Fin.lastCases ?_ ?_ i
    · funext k
      exact Steane.replaceBits_inside (slot (Fin.last N)) _ _ k
    · intro j
      funext k
      let prior := nativeSourceTapeFold initial N (fun i => width i.castSucc)
        (fun i => slot i.castSucc) (fun i => out i.castSucc)
      have hj : j.castSucc ≠ Fin.last N := Fin.castSucc_ne_last j
      have hRead : prior (slot j.castSucc k) = out j.castSucc k :=
        congrFun (ih (fun i => width i.castSucc) (fun i => slot i.castSucc) (fun i => out i.castSucc)
          (fun i l h => hDisjoint i.castSucc l.castSucc (fun he => h (Fin.castSucc_injective _ he))) j) k
      exact (Steane.replaceBits_outside (slot (Fin.last N)) prior (out (Fin.last N)) (slot j.castSucc k)
        (hDisjoint _ _ hj k)).trans hRead

/-- Distinct local raw branches occupy distinct final protected tapes. -/
theorem nativeSourceTapeFold_injective {N : ℕ} {R : Fin N → Type*} (width : Fin N → ℕ)
    (initial : Qubits (Fintype.card (NativeSourceTapeCells width))) (record : ∀ i, R i → Qubits (width i))
    (hRecord : ∀ i, Function.Injective (record i)) :
    Function.Injective (fun r : ∀ i, R i => nativeSourceTapeFold initial N width (nativeSourceTapeSlice width)
      (fun i => record i (r i))) := by
  intro a b h
  funext i
  apply hRecord i
  have hDisjoint (i j : Fin N) (hij : i ≠ j) (k : Fin (width i)) :
      nativeSourceTapeSlice width i k ∉ Set.range (nativeSourceTapeSlice width j) := nativeSourceTapeSlice_off width hij k
  change nativeSourceTapeFold initial N width (nativeSourceTapeSlice width) (fun i => record i (a i)) =
    nativeSourceTapeFold initial N width (nativeSourceTapeSlice width) (fun i => record i (b i)) at h
  rw [← nativeSourceTapeFold_slice initial width (nativeSourceTapeSlice width) (fun k => record k (a k)) hDisjoint i,
    h,nativeSourceTapeFold_slice initial width (nativeSourceTapeSlice width) (fun k => record k (b k)) hDisjoint i]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceAttemptArrayEquiv


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1050000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest.NativeLabel
open scoped Classical

private def cvqcPrivate2_laterAttemptCast (P : Prover) (i : ℕ) {k : ℕ} (j : Fin k) :
    NativeSourceAttemptRaw P (i+j.succ.val) ≃ NativeSourceAttemptRaw P ((i+1)+j.val) :=
  Equiv.cast (congrArg (NativeSourceAttemptRaw P) (by rw [Fin.val_succ]; omega))

/-- An indexed table of the original native raw replies is exactly one
chronological attempt path. The correspondence includes empty steps. -/
def sourceAttemptArrayEquiv (P : Prover) : (i n : ℕ) →
    (∀ j : Fin n, NativeSourceAttemptRaw P (i+j.val)) ≃ AttemptPath P (2*i) n
  | i,0 => show (∀ j : Fin 0, NativeSourceAttemptRaw P (i+j.val)) ≃ Unit from Equiv.ofUnique _ _
  | i,n+1 => (Fin.consEquiv (fun j : Fin (n+1) => NativeSourceAttemptRaw P (i+j.val))).symm.trans
    ((Equiv.refl _).prodCongr ((Equiv.piCongrRight (cvqcPrivate2_laterAttemptCast P i)).trans (sourceAttemptArrayEquiv P (i+1) n)))

private theorem cvqcPrivate2_sourceAttemptArrayEquiv_succ (P : Prover) (i n : ℕ)
    (raw : ∀ j : Fin (n+1), NativeSourceAttemptRaw P (i+j.val)) :
    sourceAttemptArrayEquiv P i (n+1) raw = (raw 0,
      sourceAttemptArrayEquiv P (i+1) n (fun j => cvqcPrivate2_laterAttemptCast P i j (raw j.succ))) := rfl

/-- The exact grouped original path uses the same ket as the indexed
chronological fold of its successive responses. -/
theorem weightedAttemptPathState_eq_array (P : Prover) (msg : ℕ → Str) (scale : ℕ → ℂ)
    (i n : ℕ) (raw : ∀ j : Fin n, NativeSourceAttemptRaw P (i+j.val)) (ψ : QState P.n) :
    weightedAttemptPathState P msg scale i n (sourceAttemptArrayEquiv P i n raw) ψ =
      (List.finRange n).foldl (fun φ j =>
        response P.steps[2*(i+j.val)+1]? (msg (2*(i+j.val)+1))
          (scale (i+j.val) • response P.steps[2*(i+j.val)]? (msg (2*(i+j.val))) φ (raw j).1) (raw j).2) ψ := by
  induction n generalizing i ψ with
  | zero => rfl
  | succ n ih =>
    let φ := response P.steps[2*i+1]? (msg (2*i+1))
      (scale i • response P.steps[2*i]? (msg (2*i)) ψ (raw 0).1) (raw 0).2
    let raw' (j : Fin n) := cvqcPrivate2_laterAttemptCast P i j (raw j.succ)
    rw [cvqcPrivate2_sourceAttemptArrayEquiv_succ,List.finRange_succ,List.foldl_cons,List.foldl_map]
    change weightedAttemptPathState P msg scale (i+1) n (sourceAttemptArrayEquiv P (i+1) n raw') φ = _
    rw [ih]
    apply congrArg (fun step => (List.finRange n).foldl step φ)
    funext v j
    have hTransport (a b : ℕ) (h : a = b) (r : NativeSourceAttemptRaw P a) :
        (let s := Equiv.cast (congrArg (NativeSourceAttemptRaw P) h) r
         response P.steps[2*b+1]? (msg (2*b+1))
           (scale b • response P.steps[2*b]? (msg (2*b)) v s.1) s.2) =
        response P.steps[2*a+1]? (msg (2*a+1))
          (scale a • response P.steps[2*a]? (msg (2*a)) v r.1) r.2 := by cases h; rfl
    exact hTransport (i+j.succ.val) ((i+1)+j.val) (by rw [Fin.val_succ]; omega) (raw j.succ)

/-- The array representation preserves both original messages and both
raw reply words, in their original verifier transcript order. -/
theorem attemptPathTranscript_eq_array (P : Prover) (msg : ℕ → Str)
    (i n : ℕ) (raw : ∀ j : Fin n, NativeSourceAttemptRaw P (i+j.val)) :
    attemptPathTranscript P msg (2*i) n (sourceAttemptArrayEquiv P i n raw) =
      (List.finRange n).flatMap (fun j =>
        [(msg (2*(i+j.val)),reply P.steps[2*(i+j.val)]? (raw j).1),
         (msg (2*(i+j.val)+1),reply P.steps[2*(i+j.val)+1]? (raw j).2)]) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    let raw' (j : Fin n) := cvqcPrivate2_laterAttemptCast P i j (raw j.succ)
    rw [cvqcPrivate2_sourceAttemptArrayEquiv_succ,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change [(msg (2*i),reply P.steps[2*i]? (raw 0).1),
             (msg (2*i+1),reply P.steps[2*i+1]? (raw 0).2)] ++
      attemptPathTranscript P msg (2*(i+1)) n (sourceAttemptArrayEquiv P (i+1) n raw') = _
    rw [ih]
    apply congrArg (fun g => _ ++ (List.finRange n).flatMap g)
    funext j
    have hTransport (a b : ℕ) (h : a = b) (r : NativeSourceAttemptRaw P a) :
        (let s := Equiv.cast (congrArg (NativeSourceAttemptRaw P) h) r
         [(msg (2*b),reply P.steps[2*b]? s.1),(msg (2*b+1),reply P.steps[2*b+1]? s.2)]) =
        [(msg (2*a),reply P.steps[2*a]? r.1),(msg (2*a+1),reply P.steps[2*a+1]? r.2)] := by cases h; rfl
    exact hTransport (i+j.succ.val) ((i+1)+j.val) (by rw [Fin.val_succ]; omega) (raw j.succ)

/-- The original attempt array at round zero uses the exact submitted
step indices. -/
def sourceInitialAttemptArrayEquiv (P : Prover) (N : ℕ) :
    (∀ j : Fin N, NativeSourceAttemptRaw P j.val) ≃ AttemptPath P 0 N :=
  (Equiv.piCongrRight fun (i : Fin N) => Equiv.cast (congrArg (NativeSourceAttemptRaw P) (Nat.zero_add i.val).symm)).trans
    (sourceAttemptArrayEquiv P 0 N)

theorem weightedAttemptPathState_eq_initialArray (P : Prover) (msg : ℕ → Str) (scale : ℕ → ℂ)
    (N : ℕ) (raw : ∀ j : Fin N, NativeSourceAttemptRaw P j.val) (ψ : QState P.n) :
    weightedAttemptPathState P msg scale 0 N (sourceInitialAttemptArrayEquiv P N raw) ψ =
      (List.finRange N).foldl (fun φ j =>
        response P.steps[2*j.val+1]? (msg (2*j.val+1))
          (scale j.val • response P.steps[2*j.val]? (msg (2*j.val)) φ (raw j).1) (raw j).2) ψ := by
  let castArray (j : Fin N) : NativeSourceAttemptRaw P (0+j.val) :=
    Equiv.cast (congrArg (NativeSourceAttemptRaw P) (Nat.zero_add j.val).symm) (raw j)
  have h := weightedAttemptPathState_eq_array P msg scale 0 N castArray ψ
  have hCast : sourceInitialAttemptArrayEquiv P N raw = sourceAttemptArrayEquiv P 0 N castArray := by
    rw [sourceInitialAttemptArrayEquiv,Equiv.trans_apply]
    congr 1
  rw [hCast,h]
  apply congrArg (fun step => (List.finRange N).foldl step ψ)
  funext φ i
  have hTransport (a b : ℕ) (h : a = b) (r : NativeSourceAttemptRaw P a) :
      (let s := Equiv.cast (congrArg (NativeSourceAttemptRaw P) h) r
       response P.steps[2*b+1]? (msg (2*b+1))
         (scale b • response P.steps[2*b]? (msg (2*b)) φ s.1) s.2) =
       response P.steps[2*a+1]? (msg (2*a+1))
         (scale a • response P.steps[2*a]? (msg (2*a)) φ r.1) r.2 := by cases h; rfl
  exact hTransport i.val (0+i.val) (Nat.zero_add i.val).symm (raw i)

theorem attemptPathTranscript_eq_initialArray (P : Prover) (msg : ℕ → Str)
    (N : ℕ) (raw : ∀ j : Fin N, NativeSourceAttemptRaw P j.val) :
    attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N raw) =
      (List.finRange N).flatMap (fun j =>
        [(msg (2*j.val),reply P.steps[2*j.val]? (raw j).1),
         (msg (2*j.val+1),reply P.steps[2*j.val+1]? (raw j).2)]) := by
  let castArray (j : Fin N) : NativeSourceAttemptRaw P (0+j.val) :=
    Equiv.cast (congrArg (NativeSourceAttemptRaw P) (Nat.zero_add j.val).symm) (raw j)
  have hCast : sourceInitialAttemptArrayEquiv P N raw = sourceAttemptArrayEquiv P 0 N castArray := by
    rw [sourceInitialAttemptArrayEquiv,Equiv.trans_apply]
    congr 1
  rw [hCast,attemptPathTranscript_eq_array P msg 0 N castArray]
  apply congrArg (fun f => (List.finRange N).flatMap f)
  funext j
  have hTransport (a b : ℕ) (h : a = b) (r : NativeSourceAttemptRaw P a) :
      (let s := Equiv.cast (congrArg (NativeSourceAttemptRaw P) h) r
       [(msg (2*b),reply P.steps[2*b]? s.1),(msg (2*b+1),reply P.steps[2*b+1]? s.2)]) =
      [(msg (2*a),reply P.steps[2*a]? r.1),(msg (2*a+1),reply P.steps[2*a+1]? r.2)] := by cases h; rfl
  exact hTransport j.val (0+j.val) (Nat.zero_add j.val).symm (raw j)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLiteralPathArray


set_option autoImplicit false
set_option maxRecDepth 5300
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private theorem cvqcPrivate3_dependentConstant_apply_eq_fold {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (initial : V) (K : Fin n → V →ₗ[ℝ] V) :
    dependentChronologicalApply (fun _ => V) initial n K =
      (List.finRange n).foldl (fun state i => K i state) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dependentChronologicalApply_succ,List.finRange_succ_last,List.foldl_append,List.foldl_map,ih]
    rfl

private noncomputable def cvqcPrivate3_nativeLiteralChoiceMap (P : Prover) {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (tag : ℕ × Bool) (setup : RSPAttemptSetupCoins bits)
    (z : RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P tag.1) :
    NativeSourceKetHistory P.n 0 →ₗ[ℝ] NativeSourceKetHistory P.n 0 :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single
    (nativeSourceLiteralAttempt P tag.1 tag.2 (request tag.1 p.1) decode (rspAttemptCoinsFromSections setup z.1) z.2 p) 1

private theorem cvqcPrivate3_nativeSourceCoreTaggedStep_eq_sum (P : Prover) (S : QFHEScheme) (κ L bits i : ℕ) (kept : Bool)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (setup : RSPAttemptSetupCoins bits) :
    nativeSourceCoreTaggedStep P S κ L decode request (i,kept) =
      ∑ z : RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P i,
        cvqcPrivate3_nativeLiteralChoiceMap P decode request (i,kept) setup z := by
  apply Finsupp.lhom_ext
  intro p r
  rw [show Finsupp.single p r = r • (Finsupp.single p (1 : ℝ)) by simp]
  rw [map_smul,map_smul]
  congr 1
  rw [nativeSourceCoreTaggedStep_literal P S κ L bits i kept decode request setup]
  simp only [LinearMap.sum_apply,cvqcPrivate3_nativeLiteralChoiceMap,Finsupp.linearCombination_single,one_smul]

private theorem cvqcPrivate3_foldChoice_single {I H : Type*} (indices : List I) (call : I → H → H) (start : H) :
    indices.foldl (fun state i => Finsupp.linearCombination ℝ
      (fun p => Finsupp.single (call i p) (1 : ℝ)) state) (Finsupp.single start (1 : ℝ)) =
      Finsupp.single (indices.foldl (fun state i => call i state) start) 1 := by
  induction indices generalizing start with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons,Finsupp.linearCombination_single,one_smul,ih]

/-- The whole real live-core chronology is the finite sum over the
literal independent cipher tapes and original two-reply outcome arrays.
The setup array is shared with the fixed keep windows. -/
theorem nativeSourceCoreWindowPaths_literalArray {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (setup : Fin N → RSPAttemptSetupCoins bits)
    (decode : RSPFirstDecoder) (ψ : QState P.n) :
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length N
    let req := rspIndexedRequest C₀ d modes coins
    let axes k := sourceRequestAxes (req (windows.before[k]?.getD ([],0)).2)
    let retained i := decide (i ∈ rspKeptIndices choose modes.length N)
    nativeSourceCoreWindowPaths P S κ L windows decode (fun i _ => req i) (fun k _ => axes k) ψ =
      ∑ cipher : (Fin N → RSPAttemptCipherCoins S κ L), ∑ outputs : (∀ i : Fin N, NativeSourceAttemptRaw P i.val),
        Finsupp.single ((List.finRange N).foldl (fun st i => nativeSourceLiteralAttempt P i.val (retained i.val)
          (req i.val) decode (rspAttemptCoinsFromSections (setup i) (cipher i)) (outputs i) st) ([],ψ)) 1 := by
  intro choose windows req axes retained
  let V := NativeSourceKetHistory P.n 0
  let initial : V := Finsupp.single ([],ψ) 1
  let request := fun i (_ : List NativeSourcePublicRecord) => req i
  let X (i : Fin N) := RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P i.val
  let call (i : Fin N) (z : X i) := cvqcPrivate3_nativeLiteralChoiceMap P decode request (i.val,retained i.val) (setup i) z
  let K (i : Fin N) := nativeSourceCoreTaggedStep P S κ L decode request (i.val,retained i.val)
  rw [nativeSourceCoreWindowPaths_eq_originalOrder P C₀ d N modes coins decode ψ]
  have hIndices : (List.finRange N).map Fin.val = List.range N := by
    apply List.ext_getElem
    · simp
    · intros; simp
  change (List.range N).foldl (fun st i => nativeSourceCoreTaggedStep P S κ L decode request (i,retained i) st)
    initial = _
  rw [← hIndices,List.foldl_map]
  change (List.finRange N).foldl (fun st i => K i st) initial = _
  rw [← cvqcPrivate3_dependentConstant_apply_eq_fold N initial K]
  have hK (i : Fin N) : K i = ∑ z : X i, (1 : ℝ) • call i z := by
    simp only [one_smul,K,call,X]
    exact cvqcPrivate3_nativeSourceCoreTaggedStep_eq_sum P S κ L bits i.val (retained i.val) decode request (setup i)
  rw [funext hK]
  rw [dependentChronologicalApply_independentChoices (V := fun _ => V) N initial X (fun _ _ => 1) call]
  simp only [Finset.prod_const_one,one_smul]
  let E : (∀ i, X i) ≃ ((Fin N → RSPAttemptCipherCoins S κ L) × (∀ i : Fin N, NativeSourceAttemptRaw P i.val)) := {
    toFun v := (fun i => (v i).1,fun i => (v i).2)
    invFun v i := (v.1 i,v.2 i)
    left_inv v := by funext i; exact Prod.eta _
    right_inv v := by rcases v with ⟨_,_⟩; rfl }
  let f (z : (Fin N → RSPAttemptCipherCoins S κ L) × (∀ i : Fin N, NativeSourceAttemptRaw P i.val)) :=
    dependentChronologicalApply (fun _ => V) initial N (fun i => call i (E.symm z i))
  change (∑ z, f (E z)) = _
  rw [E.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cip _
  apply Finset.sum_congr rfl
  intro raw _
  rw [show f (cip,raw) = dependentChronologicalApply (fun _ => V) initial N (fun i => call i (cip i,raw i)) from rfl,
    cvqcPrivate3_dependentConstant_apply_eq_fold]
  exact cvqcPrivate3_foldChoice_single (List.finRange N) (fun i p => nativeSourceLiteralAttempt P i.val (retained i.val)
    (req i.val) decode (rspAttemptCoinsFromSections (setup i) (cip i)) (raw i) p) ([],ψ)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeAttemptLayout


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open NativeTapeTemplate
open scoped Classical

/-- The local attempt uses the original two reply sizes, one label
row, one active selector, and the actual native formatter workspace. -/
def nativeSourceAttemptSlices (first second work : ℕ) : Fin 6 → ℕ := ![first,second,9,1,42,work]

abbrev nativeSourceAttemptTapeWidth (first second work : ℕ) :=
  Fintype.card (NativeSourceTapeCells (nativeSourceAttemptSlices first second work))

theorem nativeSourceAttemptTapeWidth_eq (first second work : ℕ) :
    nativeSourceAttemptTapeWidth first second work = first+second+work+52 := by
  rw [show nativeSourceAttemptTapeWidth first second work = ∑ i, nativeSourceAttemptSlices first second work i from
    nativeSourceTapeSlices_width (nativeSourceAttemptSlices first second work)]
  simp [Fin.sum_univ_succ,nativeSourceAttemptSlices]
  omega

noncomputable def nativeSourceAttemptFirstRaw (first second work : ℕ) :
    Fin first ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 0

noncomputable def nativeSourceAttemptSecondRaw (first second work : ℕ) :
    Fin second ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 1

noncomputable def nativeSourceAttemptAnswer (first second work : ℕ) :
    Fin 9 ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 2

noncomputable def nativeSourceAttemptActive (first second work : ℕ) :
    Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 3 ⟨0,by change 0 < 1; omega⟩

noncomputable def nativeSourceAttemptScratch (first second work : ℕ) :
    Fin 42 ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 4

noncomputable def nativeSourceAttemptWork (first second work : ℕ) :
    Fin work ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 5

/-- Raw replies and work start blank. The actual phase selector is
written once when the fixed advice tape is prepared. -/
noncomputable def nativeSourceAttemptSeed (first second work : ℕ) :
    Qubits (nativeSourceAttemptTapeWidth first second work) :=
  fun i => decide (i = nativeSourceAttemptActive first second work)

theorem nativeSourceAttemptSeed_read (first second work : ℕ) :
    nativeSourceAttemptSeed first second work (nativeSourceAttemptActive first second work) = true := by
  simp [nativeSourceAttemptSeed]

theorem nativeSourceAttemptSeed_blank (first second work : ℕ) (stage : Fin 6) (h : stage ≠ 3)
    (j : Fin (nativeSourceAttemptSlices first second work stage)) :
    nativeSourceAttemptSeed first second work (nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) stage j) = false := by
  apply decide_eq_false
  intro he
  exact nativeSourceTapeSlice_off (nativeSourceAttemptSlices first second work) h j
    ⟨⟨0,by change 0 < 1; omega⟩,he.symm⟩

/-- The formatter reads the original two raw rows and uses only its
own separately allocated workspace. -/
noncomputable def nativeSourceAttemptProgramLayout (first second work : ℕ) :
    ProgramLayout (nativeSourceAttemptTapeWidth first second work) (first+second) work :=
  let width := nativeSourceAttemptSlices first second work
  let left := nativeSourceAttemptFirstRaw first second work
  let right := nativeSourceAttemptSecondRaw first second work
  let e : (Fin first ⊕ Fin second) ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
    ⟨Sum.elim left right,by
      intro i j h
      cases i with
      | inl a =>
        cases j with
        | inl b => exact congrArg Sum.inl (left.injective h)
        | inr b => exact (nativeSourceTapeSlice_off width (by decide : (0 : Fin 6) ≠ 1) a ⟨b,h.symm⟩).elim
      | inr a =>
        cases j with
        | inl b => exact (nativeSourceTapeSlice_off width (by decide : (1 : Fin 6) ≠ 0) a ⟨b,h.symm⟩).elim
        | inr b => exact congrArg Sum.inr (right.injective h)⟩
  { source := finSumFinEquiv.symm.toEmbedding.trans e
    work := nativeSourceAttemptWork first second work
    disjoint := by
      intro i j h
      change e (finSumFinEquiv.symm i) = _ at h
      revert h
      cases finSumFinEquiv.symm i with
      | inl a =>
        intro h
        exact nativeSourceTapeSlice_off width (by decide : (0 : Fin 6) ≠ 5) a ⟨j,h.symm⟩
      | inr a =>
        intro h
        exact nativeSourceTapeSlice_off width (by decide : (1 : Fin 6) ≠ 5) a ⟨j,h.symm⟩ }

def nativeSourceAttemptFirstTemplate (first second : ℕ) : Template (first+second) :=
  List.ofFn fun i : Fin first => Sum.inr (Fin.castAdd second i)

def nativeSourceAttemptSecondTemplate (first second : ℕ) : Template (first+second) :=
  List.ofFn fun i : Fin second => Sum.inr (Fin.natAdd first i)

theorem nativeSourceAttemptFirstTemplate_value (first second work : ℕ)
    (a : Qubits (nativeSourceAttemptTapeWidth first second work)) :
    instantiate (a ∘ (nativeSourceAttemptProgramLayout first second work).source)
      (nativeSourceAttemptFirstTemplate first second) = List.ofFn (a ∘ nativeSourceAttemptFirstRaw first second work) := by
  simp only [instantiate,nativeSourceAttemptFirstTemplate,List.map_ofFn,Function.comp_def,Sum.elim_inr]
  congr 1
  funext j
  simp only [nativeSourceAttemptProgramLayout,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem nativeSourceAttemptSecondTemplate_value (first second work : ℕ)
    (a : Qubits (nativeSourceAttemptTapeWidth first second work)) :
    instantiate (a ∘ (nativeSourceAttemptProgramLayout first second work).source)
      (nativeSourceAttemptSecondTemplate first second) = List.ofFn (a ∘ nativeSourceAttemptSecondRaw first second work) := by
  simp only [instantiate,nativeSourceAttemptSecondTemplate,List.map_ofFn,Function.comp_def,Sum.elim_inr]
  congr 1
  funext j
  simp only [nativeSourceAttemptProgramLayout,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The original raw pair is installed before the private formatter. -/
noncomputable def nativeSourceAttemptRawPair {first second : ℕ} (work : ℕ)
    (u : Qubits first) (v : Qubits second) : Qubits (nativeSourceAttemptTapeWidth first second work) :=
  Steane.replaceBits (nativeSourceAttemptSecondRaw first second work)
    (Steane.replaceBits (nativeSourceAttemptFirstRaw first second work)
      (nativeSourceAttemptSeed first second work) u) v

theorem nativeSourceAttemptRawPair_first {first second : ℕ} (work : ℕ)
    (u : Qubits first) (v : Qubits second) :
    nativeSourceAttemptRawPair work u v ∘ nativeSourceAttemptFirstRaw first second work = u := by
  funext j
  exact (Steane.replaceBits_outside (nativeSourceAttemptSecondRaw first second work) _ v _
    (nativeSourceTapeSlice_off (nativeSourceAttemptSlices first second work) (by decide : (0 : Fin 6) ≠ 1) j)).trans
    (Steane.replaceBits_inside _ _ _ j)

theorem nativeSourceAttemptRawPair_second {first second : ℕ} (work : ℕ)
    (u : Qubits first) (v : Qubits second) :
    nativeSourceAttemptRawPair work u v ∘ nativeSourceAttemptSecondRaw first second work = v :=
  funext (Steane.replaceBits_inside _ _ _)

theorem nativeSourceAttemptRawPair_outside {first second : ℕ} (work : ℕ)
    (u : Qubits first) (v : Qubits second) (stage : Fin 6) (hFirst : stage ≠ 0) (hSecond : stage ≠ 1)
    (j : Fin (nativeSourceAttemptSlices first second work stage)) :
    let w := nativeSourceAttemptSlices first second work
    let i := nativeSourceTapeSlice w stage j
    nativeSourceAttemptRawPair work u v i = nativeSourceAttemptSeed first second work i := by
  intro w i
  exact (Steane.replaceBits_outside (nativeSourceAttemptSecondRaw first second work) _ v i
    (nativeSourceTapeSlice_off w hSecond j)).trans
    (Steane.replaceBits_outside (nativeSourceAttemptFirstRaw first second work) _ u i
      (nativeSourceTapeSlice_off w hFirst j))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeFormattedAttempt


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Read the two original replies of a fixed test or preparation, then
write its decoded vote or retained label into the actual formatter's
protected output ports. Both original raw records remain available. -/
theorem nativeSourceTapeFormattedAttempt_run {S : QFHEScheme} {κ L bits tape width cap t : ℕ} {f : Str → Str}
    (P : Prover) (k i : ℕ) (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (F : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (firstRaw : Fin (nativeOriginalSourceStep P k i false).outW.length ↪ Fin tape)
    (secondRaw : Fin (nativeOriginalSourceStep P k i true).outW.length ↪ Fin tape)
    (a : Qubits tape) (hFirst : ∀ j, a (firstRaw j) = false) (hSecond : ∀ j, a (secondRaw j) = false)
    (hDisjoint : ∀ j, secondRaw j ∉ Set.range firstRaw)
    (hWork : ∀ j, a (F.work j) = false)
    (hWorkFirst : ∀ j, F.work j ∉ Set.range firstRaw)
    (hWorkSecond : ∀ j, F.work j ∉ Set.range secondRaw)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (ψ : QState (nativeSourceWidth P.n k)) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let packet := rspAttemptFirstPacket request coins
    let stage : NativeSourceRecordedStage (nativeSourceWidth P.n k) tape := nativeSourceProgramStage M F w hTime hCap
    let C := nativeSourceFixedAttempt P k i request coins firstRaw secondRaw ++ stage.circuit
    runLayered C (withPacket ψ a) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let live := response (some next) request.secondMessage (response (some first) packet ψ u) v
        let tape₁ := Steane.replaceBits secondRaw (Steane.replaceBits firstRaw a u) v
        withPacket live (stage.next tape₁ ()) := by
  intro first next packet stage C
  let W := nativeSourceFixedAttempt P k i request coins firstRaw secondRaw
  let placed (u : Qubits first.outW.length) (v : Qubits next.outW.length) :=
    withPacket (response (some next) request.secondMessage (response (some first) packet ψ u) v)
      (Steane.replaceBits secondRaw (Steane.replaceBits firstRaw a u) v)
  have hRun : runLayered W (withPacket ψ a) = ∑ u, ∑ v, placed u v :=
    nativeSourceFixedAttempt_run P k i request coins firstRaw secondRaw a hFirst hSecond hDisjoint ψ
  have hSum : runLayered stage.circuit (∑ u, ∑ v, placed u v) =
      ∑ u, ∑ v, runLayered stage.circuit (placed u v) := by
    rw [← nativeCircuitLinear_apply,map_sum]
    simp only [map_sum,nativeCircuitLinear_apply]
  change runLayered (W++stage.circuit) (withPacket ψ a) = _
  rw [show runLayered (W++stage.circuit) (withPacket ψ a) =
    runLayered stage.circuit (runLayered W (withPacket ψ a)) from List.foldl_append ..,hRun,hSum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  let b := Steane.replaceBits secondRaw (Steane.replaceBits firstRaw a u) v
  have hb (j : Fin (Padded.width M.toTM2ComputableAux cap t)) : b (F.work j) = false := by
    exact (Steane.replaceBits_outside secondRaw _ v _ (hWorkSecond j)).trans
      ((Steane.replaceBits_outside firstRaw a u _ (hWorkFirst j)).trans (hWork j))
  have hStage := nativeSourceProgramStage_replays (n := nativeSourceWidth P.n k) M F w hTime hCap b hb [] trivial
  let live := response (some next) request.secondMessage (response (some first) packet ψ u) v
  have hExact := hStage.1 live
  change runLayered stage.circuit (withPacket live b) = ∑ _ : Unit, withPacket live (stage.next b ()) at hExact
  simpa only [Fintype.sum_unique] using hExact

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeReentry


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical Matrix

/-- A fresh protected tape row receives the new label and releases the
same chart workspace for the original second prover response. -/
def nativeSourceTapeReentryLayout (n tape : ℕ) (answer : Fin 9 ↪ Fin tape) :
    MarkedReentryLayout n (regularTagWidth n+tape) where
  data := coreWire (regularTagWidth n) tape
  answer := answer.trans (packetWire (regularTagWidth n) tape)
  answerOff i := by
    rintro ⟨j,h⟩
    have hVal := congrArg Fin.val h
    change j.val = regularTagWidth n+(answer i).val at hVal
    omega

private theorem cvqcPrivate6_replaceBits_follow_embedding {m tape d : ℕ} (e : Fin d ↪ Fin tape) (f : Fin tape ↪ Fin m)
    (x : Qubits m) (a : Qubits d) :
    Steane.replaceBits (e.trans f) x a ∘ f = Steane.replaceBits e (x ∘ f) a := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    exact (Steane.replaceBits_inside (e.trans f) x a j).trans (Steane.replaceBits_inside e (x ∘ f) a j).symm
  · have hOff : f i ∉ Set.range (e.trans f) := fun ⟨j,hj⟩ => h ⟨j,f.injective hj⟩
    exact (Steane.replaceBits_outside (e.trans f) x a (f i) hOff).trans
      (Steane.replaceBits_outside e (x ∘ f) a i h).symm

/-- Moving the reconstructed answer to the protected row gives exactly
the local recorded ket used in the phase and ideal matrix families.
Every other tape cell still carries the original history. -/
theorem nativeSourceTapeMoveLabel_sum {n tape : ℕ} (answer : Fin 9 ↪ Fin tape)
    (a : Qubits tape) (hBlank : ∀ j, a (answer j) = false) (ψ : QState (regularTagWidth n)) :
    runLayered (nativeSourceTapeReentryLayout n tape answer).moveLabel (withPacket ψ a) =
      ∑ v : Qubits 9, withPacket (retainedRecordedKet v ψ ∘ retainedLayoutBasis n) (Steane.replaceBits answer a v) := by
  let m := regularTagWidth n+tape
  let L := nativeSourceTapeReentryLayout n tape answer
  let p := packetWire (regularTagWidth n) tape
  have hFresh (s : Qubits m) (h : ∃ j, s (L.answer j) = true) : withPacket ψ a s = 0 := by
    obtain ⟨j,hj⟩ := h
    apply if_neg
    intro he
    have hBit : s (L.answer j) = a (answer j) := congrFun he (answer j)
    rw [hj,hBlank] at hBit
    contradiction
  funext x
  let y := x ∘ L.data
  let b := x ∘ p
  let v := b ∘ answer
  let base := Steane.replaceBits answer b (fun _ => false)
  let φ (u : Qubits (regularTagWidth n)) := if base = a then ψ u else 0
  have hAnswer (u : Qubits 9) : Steane.replaceBits L.answer x u ∘ p = Steane.replaceBits answer b u :=
    cvqcPrivate6_replaceBits_follow_embedding answer p x u
  have hFiber (u : Qubits (regularTagWidth n)) :
      withPacket ψ a (Steane.replaceBits L.data (Steane.replaceBits L.answer x (fun _ => false)) u) = φ u := by
    let s := Steane.replaceBits L.answer x (fun _ => false)
    have hTail : Steane.replaceBits L.data s u ∘ p = base := by
      rw [show base = s ∘ p from (hAnswer (fun _ => false)).symm]
      funext j
      apply Steane.replaceBits_outside
      rintro ⟨k,hk⟩
      have hv := congrArg Fin.val hk
      change k.val = regularTagWidth n+j.val at hv
      omega
    have hCore : Steane.replaceBits L.data s u ∘ coreWire (regularTagWidth n) tape = u := by
      funext j
      exact Steane.replaceBits_inside L.data s u j
    change withPacket ψ a (Steane.replaceBits L.data s u) = _
    change (if Steane.replaceBits L.data s u ∘ p = a then
      ψ (Steane.replaceBits L.data s u ∘ coreWire (regularTagWidth n) tape) else 0) = _
    rw [hTail,hCore]
  have hReturn : Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y = x := by
    change Steane.replaceBits L.data (Steane.replaceBits L.answer x (x ∘ L.answer)) (x ∘ L.data) = x
    rw [Steane.replaceBits_restrict,Steane.replaceBits_restrict]
  have hMove := L.moveLabel_fiber (withPacket ψ a) hFresh x φ hFiber v y
  rw [hReturn] at hMove
  rw [hMove,Finset.sum_apply,Finset.sum_eq_single v]
  · have hSame : base = a ↔ b = Steane.replaceBits answer a v := by
      constructor
      · intro h
        funext j
        by_cases hj : j ∈ Set.range answer
        · obtain ⟨i,rfl⟩ := hj
          exact (Steane.replaceBits_inside answer a v i).symm
        · exact ((Steane.replaceBits_outside _ _ _ _ hj).symm.trans (congrFun h j)).trans
            (Steane.replaceBits_outside _ _ _ _ hj).symm
      · intro h
        funext j
        by_cases hj : j ∈ Set.range answer
        · obtain ⟨i,rfl⟩ := hj
          exact (Steane.replaceBits_inside _ _ _ i).trans (hBlank i).symm
        · exact ((Steane.replaceBits_outside _ _ _ _ hj).trans (congrFun h j)).trans
            (Steane.replaceBits_outside _ _ _ _ hj)
    have hClear : (∀ j, y ((retainedLabelLayout n).report j) = false) ↔
        y ∘ (retainedLabelLayout n).report = (fun _ => false) := ⟨funext,congrFun⟩
    change (if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
      reportSlice (retainedLabelLayout n) v φ y else 0) =
      (if b = Steane.replaceBits answer a v then
        (retainedRecordedKet v ψ ∘ retainedLayoutBasis n) y else 0)
    simp only [Function.comp_apply,retainedRecordedKet,Equiv.symm_apply_apply,← hSame,φ,reportSlice,hClear]
    by_cases hBase : base = a <;> by_cases hClear' : y ∘ (retainedLabelLayout n).report = (fun _ => false) <;>
      simp only [hBase,hClear',if_true,if_false]
  · intro w _ hw
    have hNe : b ≠ Steane.replaceBits answer a w := by
      intro h
      apply hw
      funext i
      exact ((congrFun h (answer i)).trans (Steane.replaceBits_inside _ _ _ i)).symm
    exact if_neg hNe
  · simp

/-- The original reserved second reply acts on each retained state
and records the same raw measurement in its protected response row. -/
theorem nativeSourceTapeReenteredSecond_run {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (dst : Fin (reentryResponseStep B anchor message).outW.length ↪ Fin tape)
    (a : Qubits tape) (hBlank : ∀ j, a (dst j) = false) (ψ : QState (regularTagWidth n)) :
    runLayered (nativeSourceFixedReply (reentryResponseStep B anchor message) [] dst) (withPacket ψ a) =
      ∑ raw : Qubits B.outW.length, withPacket (nativeMarkedSecondLinear B anchor message raw ψ)
        (Steane.replaceBits dst a (reentryResponseReport B anchor message raw)) := by
  let s := reentryResponseStep B anchor message
  let E := reentryResponseReport B anchor message
  rw [nativeSourceFixedReply_run s [] dst a hBlank ψ]
  rw [← E.sum_comp (fun r => withPacket (response (some s) [] ψ r) (Steane.replaceBits dst a r))]
  apply Finset.sum_congr rfl
  intro raw _
  have h := nativeMarkedSecondLinear_eq_answerOperator B anchor message raw
  have hVec := congrArg (· *ᵥ ψ) h
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',answerOperator_apply] at hVec
  exact congrArg (fun u => withPacket u (Steane.replaceBits dst a (E raw))) hVec.symm

/-- Moving a reconstructed label and taking the original second reply
implements the retained branch with both exact protected records. -/
theorem nativeSourceTapeReconstructedSecond_run {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (answer : Fin 9 ↪ Fin tape)
    (dst : Fin (reentryResponseStep B anchor message).outW.length ↪ Fin tape)
    (a : Qubits tape) (hAnswer : ∀ j, a (answer j) = false) (hBlank : ∀ j, a (dst j) = false)
    (hApart : ∀ j, dst j ∉ Set.range answer) (ψ : QState (regularTagWidth n)) :
    runLayered ((nativeSourceTapeReentryLayout n tape answer).moveLabel ++
      nativeSourceFixedReply (reentryResponseStep B anchor message) [] dst) (withPacket ψ a) =
      ∑ v : Qubits 9, ∑ raw : Qubits B.outW.length,
        withPacket (nativeMarkedSecondLinear B anchor message raw (retainedRecordedKet v ψ ∘ retainedLayoutBasis n))
          (Steane.replaceBits dst (Steane.replaceBits answer a v) (reentryResponseReport B anchor message raw)) := by
  let first := (nativeSourceTapeReentryLayout n tape answer).moveLabel
  let next := nativeSourceFixedReply (reentryResponseStep B anchor message) [] dst
  change runLayered (first++next) (withPacket ψ a) = _
  rw [show runLayered (first++next) (withPacket ψ a) = runLayered next (runLayered first (withPacket ψ a)) from List.foldl_append ..,
    nativeSourceTapeMoveLabel_sum answer a hAnswer ψ,← nativeCircuitLinear_apply,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [nativeCircuitLinear_apply]
  exact nativeSourceTapeReenteredSecond_run B anchor message dst _
    (fun j => (Steane.replaceBits_outside answer a v _ (hApart j)).trans (hBlank j)) _

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedPriorHistory


set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- A completed physical attempt contributes its actual two raw
reports, saved G/B bit, and required side to the prefix counter. -/
abbrev CounterRecord {n N extra : ℕ} (A : MarkedRuntimeAttempt n N extra) :=
  Qubits A.first.outW.length × Qubits A.second.outW.length × Bool × Bool

def counterRecord {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : Fin N)
    (x : Qubits (arenaWidth n N extra)) : CounterRecord (A i) :=
  (fun j => x (arenaTail n N extra ((A i).firstPorts.report j)),
    fun j => x (arenaTail n N extra ((A i).secondPorts.report j)),
    x (attemptPlacement n N extra i (kept n).history),
    x (attemptPlacement n N extra i (outcome n .expectedBad)))

abbrev CounterHistory {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) {t : ℕ} (ht : t ≤ N) :=
  (i : Fin t) → CounterRecord (A ⟨i.val,i.isLt.trans_le ht⟩)

def counterHistory {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) {t : ℕ} (ht : t ≤ N)
    (x : Qubits (arenaWidth n N extra)) : CounterHistory A ht :=
  fun i => counterRecord A ⟨i.val,i.isLt.trans_le ht⟩ x

noncomputable def decodeCounterHistory {S : QFHEScheme} {n N extra t : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (ht : t ≤ N) (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (original : Str) (tape : RSPMarkedTape modes.length) (history : CounterHistory A ht) :
    SourceCounters t modes.length d :=
  let packet (i : ℕ) : Str × Str := if h : i < t then
    ((List.ofFn (history ⟨i,h⟩).1).take clip,(List.ofFn (history ⟨i,h⟩).2.1).take clip) else ([],[])
  let bad (i : ℕ) : Bool := if h : i < t then !(history ⟨i,h⟩).2.2.1 else false
  let expected (i : ℕ) : Bool := if h : i < t then (history ⟨i,h⟩).2.2.2 else false
  rspIndexedMarkedCounters decode C₀ d modes (fun i => rspAttemptCoinsAt S κ L bits i original) packet tape bad expected t

/-- The actual counter at a clock is a function of the protected seed
and the complete earlier physical records. No current input is read. -/
theorem nativeMarkedRunCounters_eq_counterHistory {S : QFHEScheme} {n N extra seedWidth t : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (ht : t ≤ N) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) (x : Qubits (arenaWidth n N extra)) :
    nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape t x =
      decodeCounterHistory (S := S) A ht decode C₀ d κ L bits clip modes
        (List.ofFn (x ∘ arenaTail n N extra ∘ seed)) (tape x) (counterHistory A ht x) := by
  unfold nativeMarkedRunCounters decodeCounterHistory
  apply rspIndexedMarkedCounters_prefix_congr
  · intro j hj
    rfl
  · intro j hj
    have hN : j < N := hj.trans_le ht
    simp only [rawReply,dif_pos hj,dif_pos hN,counterHistory,counterRecord]
  · intro j hj
    have hN : j < N := hj.trans_le ht
    simp only [goodHistoryRead,dif_pos hj,dif_pos hN,counterHistory,counterRecord]
  · intro j hj
    have hN : j < N := hj.trans_le ht
    simp only [outcomeRead,dif_pos hj,dif_pos hN,counterHistory,counterRecord]

end QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedRuntimeAttempt NativeTapeTemplate
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The exact original raw replies and copied signed outcomes of earlier
attempts jointly survive the current compiled circuit. -/
theorem scheduled_priorHistoryFiber {rounds cap time privateWidth t : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) (ht : t ≤ i.val) (work : Fin rounds → Fin privateWidth ↪ Fin base) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire))
      (anchors : Fin rounds → Fin 9),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchors j)
    let hN : t ≤ rounds := ht.trans i.isLt.le
    ∀ (record : CounterHistory A hN) (ψ : QState area),
    markedHistoryFiber (counterHistory A hN) record (runLayered ((A i).circuit i) ψ) =
      runLayered ((A i).circuit i) (markedHistoryFiber (counterHistory A hN) record ψ) := by
  intro W reserved extra area baseWire formats anchors A hN record ψ
  apply runLayered_historyFiber_family ((A i).circuit i) (fun j : Fin t => counterRecord A ⟨j.val,j.isLt.trans_le hN⟩)
    record _ ψ
  intro j ξ
  let old : Fin rounds := ⟨j.val,j.isLt.trans_le hN⟩
  have hOld : old < i := j.isLt.trans_le ht
  let fmt := (formats i).inBank (show Set.range ((work i).trans baseWire) ⊆ Set.range baseWire from by
    rintro u ⟨k,rfl⟩
    exact ⟨work i k,rfl⟩)
  let first (x : Qubits area) : Qubits (A old).first.outW.length :=
    x ∘ ((A old).firstPorts.report.trans (arenaTail P.n rounds extra))
  let second (x : Qubits area) : Qubits (A old).second.outW.length :=
    x ∘ ((A old).secondPorts.report.trans (arenaTail P.n rounds extra))
  let auxWire (b : Bool) : Fin (width P.n) := if b then (kept P.n).history else outcome P.n .expectedBad
  let aux (x : Qubits area) := (x (attemptPlacement P.n rounds extra old (auxWire true)),
    x (attemptPlacement P.n rounds extra old (auxWire false)))
  have hAuxOff (b : Bool) : auxWire b ∉ Set.range (proverCore P.n) := by
    rintro ⟨k,hk⟩
    cases b
    · exact (kept P.n).outcomeOff .expectedBad (by decide) ⟨regularTagInputWire P.n k,hk⟩
    · exact (kept P.n).historyOffData ⟨regularTagInputWire P.n k,hk⟩
  have hFirst (ξ : QState area) :
      markedHistoryFiber first (record j).1 (runLayered ((A i).circuit i) ξ) =
      runLayered ((A i).circuit i) (markedHistoryFiber first (record j).1 ξ) :=
    scheduledMarkedAttempt_placedFormat_rawFiber (time := time) P base M hWidth i old false hOld fmt
      (anchors i) (record j).1 ξ
  have hSecond (ξ : QState area) :
      markedHistoryFiber second (record j).2.1 (runLayered ((A i).circuit i) ξ) =
      runLayered ((A i).circuit i) (markedHistoryFiber second (record j).2.1 ξ) :=
    scheduledMarkedAttempt_placedFormat_rawFiber (time := time) P base M hWidth i old true hOld fmt
      (anchors i) (record j).2.1 ξ
  have hAux (ξ : QState area) :
      markedHistoryFiber aux (record j).2.2 (runLayered ((A i).circuit i) ξ) =
      runLayered ((A i).circuit i) (markedHistoryFiber aux (record j).2.2 ξ) :=
    scheduledMarkedAttempt_olderAuxFiber (time := time) P base M hWidth i old hOld.ne (work i) auxWire hAuxOff
      (fun q => (q true,q false)) (record j).2.2 (formats i) (anchors i) ξ
  have hTail (ξ : QState area) := runLayered_historyFiber_pair ((A i).circuit i) second aux
    (record j).2.1 (record j).2.2 hSecond hAux ξ
  have hAll := runLayered_historyFiber_pair ((A i).circuit i) first (fun x => (second x,aux x))
    (record j).1 ((record j).2.1,(record j).2.2) hFirst hTail ξ
  exact hAll

/-- The current circuit preserves every joint event defined from its
earlier counters and the protected original/auxiliary tape. In
particular, the current private keep bit can be retained in that event. -/
theorem scheduled_priorCounterFiber {S : QFHEScheme} {rounds cap time privateWidth tapeWidth original t : ℕ}
    {f : Str → Str} {H : Type*} [DecidableEq H] (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) (ht : t ≤ i.val) (work : Fin rounds → Fin privateWidth ↪ Fin base)
    (tapeInBase : Fin tapeWidth ↪ Fin base) (hOff : ∀ j, tapeInBase j ∉ Set.range (work i))
    (seedInTape : Fin original ↪ Fin tapeWidth) (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ)
    (modes : List RSPComputationMode) (tape : Qubits tapeWidth → RSPMarkedTape modes.length)
    (event : SourceCounters t modes.length d → Qubits tapeWidth → H) (h : H) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire))
      (anchors : Fin rounds → Fin 9) (ψ : QState area),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchors j)
    let seed := (seedInTape.trans tapeInBase).trans (NativePacket.coreWire base reserved)
    let readTape (x : Qubits area) := x ∘ baseWire ∘ tapeInBase
    let read (x : Qubits area) :=
      event (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (tape ∘ readTape) t x) (readTape x)
    markedHistoryFiber read h (runLayered ((A i).circuit i) ψ) =
      runLayered ((A i).circuit i) (markedHistoryFiber read h ψ) := by
  intro W reserved extra area baseWire formats anchors ψ A seed readTape read
  let hN : t ≤ rounds := ht.trans i.isLt.le
  classical
  letI : DecidableEq (Qubits tapeWidth × CounterHistory A hN) := instDecidableEqProd
  let whole (x : Qubits area) := (readTape x,counterHistory A hN x)
  let recode (r : Qubits tapeWidth × CounterHistory A hN) :=
    event (decodeCounterHistory (S := S) A hN decode C₀ d κ L bits clip modes
      (List.ofFn (r.1 ∘ seedInTape)) (tape r.1) r.2) r.1
  have hDecode : recode ∘ whole = read := by
    funext x
    have h := nativeMarkedRunCounters_eq_counterHistory (S := S) A hN decode C₀ d κ L bits clip modes seed
      (tape ∘ readTape) x
    exact congrArg (fun counts => event counts (readTape x)) h.symm
  have hTape (a : Qubits tapeWidth) (φ : QState area) :
      markedHistoryFiber readTape a (runLayered ((A i).circuit i) φ) =
        runLayered ((A i).circuit i) (markedHistoryFiber readTape a φ) :=
    scheduledMarkedAttempt_baseFiber (time := time) P base M hWidth i (work i) tapeInBase hOff id a
      (formats i) (anchors i) φ
  have hHistory (a : CounterHistory A hN) (φ : QState area) :
      markedHistoryFiber (counterHistory A hN) a (runLayered ((A i).circuit i) φ) =
        runLayered ((A i).circuit i) (markedHistoryFiber (counterHistory A hN) a φ) :=
    scheduled_priorHistoryFiber (time := time) P base M hWidth i ht work formats anchors a φ
  have hWhole (r : Qubits tapeWidth × CounterHistory A hN) (φ : QState area) :
      markedHistoryFiber whole r (runLayered ((A i).circuit i) φ) =
        runLayered ((A i).circuit i) (markedHistoryFiber whole r φ) := by
    obtain ⟨a,b⟩ := r
    exact runLayered_historyFiber_pair ((A i).circuit i) readTape (counterHistory A hN) a b (hTape a) (hHistory b) φ
  have hResult := runLayered_historyFiber_decode ((A i).circuit i) whole recode h hWhole ψ
  rw [hDecode] at hResult
  exact hResult

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPSourceSetupSeparation


set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel HonestSourceEval NativeMeasurement
open scoped Classical

/-- Reconstruct each parsed source coin row from its independent setup
and ciphertext seed arrays, with zero padding beyond the source bank. -/
def rspSourceSectionCoins {S : QFHEScheme} {κ L bits N : ℕ}
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L) (i : ℕ) :
    RSPAttemptCoins S κ L bits :=
  rspAttemptCoinsFromSections (if h : i < N then setup ⟨i,h⟩ else default)
    (if h : i < N then cipher ⟨i,h⟩ else default)

theorem rspSourceSectionCoins_fin {S : QFHEScheme} {κ L bits N : ℕ}
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L) (i : Fin N) :
    rspSourceSectionCoins setup cipher i.val = rspAttemptCoinsFromSections (setup i) (cipher i) := by
  simp [rspSourceSectionCoins,i.isLt]

/-- The keep decision ignores cryptographic randomness, including in
surplus attempts beyond the required bank. -/
theorem rspIndexedChoice_sections {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ K d : ℕ) (setup : Fin N → RSPAttemptSetupCoins bits) (cipher other : Fin N → RSPAttemptCipherCoins S κ L) :
    rspIndexedChoice C₀ K d (rspSourceSectionCoins setup cipher) =
      rspIndexedChoice C₀ K d (rspSourceSectionCoins setup other) := rfl

/-- Both branches of the actual request are determined by its setup,
including the count of retained preparations and the sampled test. -/
theorem rspIndexedRequest_sections {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits)
    (cipher other : Fin N → RSPAttemptCipherCoins S κ L) :
    rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup cipher) =
      rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup other) := by
  funext i
  unfold rspIndexedRequest
  rw [rspIndexedChoice_sections C₀ modes.length d setup cipher other]
  rfl

/-- The actual original tape with any later coins parses exactly into
these setup and ciphertext seeds at each source attempt. -/
theorem rspSourceSectionCoins_parse {S : QFHEScheme} {κ L bits N : ℕ}
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (suffix : Str) (i : Fin N) :
    let tape := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (setup,cipher))
    rspAttemptCoinsAt S κ L bits i.val (tape++suffix) = rspSourceSectionCoins setup cipher i.val := by
  intro tape
  rw [rspAttemptCoinsAt_append S κ L bits N i.val tape suffix List.length_ofFn i.isLt]
  rw [rspSourceSectionCoins_fin]
  have h := rspCoinTapeSections_parse S κ L bits N ((rspCoinTapeSections S κ L bits N).symm (setup,cipher)) i
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The original indexed messages as a function of the split tape. -/
def rspSourceSectionMessages {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (round : ℕ) : Str :=
  let coins := rspSourceSectionCoins setup cipher
  let req := rspIndexedRequest C₀ d modes coins (round/2)
  if round % 2 = 0 then rspAttemptFirstPacket req (coins (round/2)) else req.secondMessage

/-- The split-tape program agrees with the original source messages,
independently of any suffix bits on the retained verifier tape. -/
theorem rspSourceSectionMessages_parse {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (suffix : Str) (round : ℕ) (hRound : round < 2*N) :
    let tape := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (setup,cipher)) ++ suffix
    rspIndexedMessage S κ L bits C₀ d modes tape round = rspSourceSectionMessages C₀ d modes setup cipher round := by
  intro tape
  let coins j := rspAttemptCoinsAt S κ L bits j tape
  let other := rspSourceSectionCoins setup cipher
  have hCoins (j : ℕ) (hj : j < N) : coins j = other j := rspSourceSectionCoins_parse setup cipher suffix ⟨j,hj⟩
  have hi : round/2 < N := by omega
  have hKeep := rspKeptIndices_congr (rspIndexedChoice C₀ modes.length d coins) (rspIndexedChoice C₀ modes.length d other)
    modes.length (round/2) (fun j hj => by unfold rspIndexedChoice; rw [hCoins j (hj.trans hi)])
  have hReq : rspIndexedRequest C₀ d modes coins (round/2) = rspIndexedRequest C₀ d modes other (round/2) := by
    unfold rspIndexedRequest
    rw [hKeep,hCoins _ hi]
  change (if round % 2 = 0 then rspAttemptFirstPacket (rspIndexedRequest C₀ d modes coins (round/2)) (coins (round/2))
    else (rspIndexedRequest C₀ d modes coins (round/2)).secondMessage) = _
  rw [hReq,hCoins _ hi]
  rfl

/-- If an attempt appears in the retained prefix, the request is its
literal preparation question. Membership uses the full source horizon. -/
theorem rspIndexedRequest_of_retained {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (i : ℕ) (h : i ∈ rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length N) :
    ∃ axes, rspIndexedRequest C₀ d modes coins i = .prepare axes := by
  have hKeep : rspIndexedChoice C₀ modes.length d coins i = true :=
    (List.mem_filter.mp (List.mem_of_mem_take h)).2
  simp only [rspIndexedRequest,rspAttemptRequestAtCount,show rspChoosePreparation C₀ modes.length d (coins i).keep = true from hKeep,if_true]
  exact ⟨_,rfl⟩

/-- Membership in the fixed retained window is decided when this
attempt is reached. Later setup coins cannot change that membership. -/
theorem rspKeptIndices_mem_at {i N : ℕ} (choose : ℕ → Bool) (K : ℕ) (hi : i < N) :
    i ∈ rspKeptIndices choose K N ↔ choose i = true ∧ (rspKeptIndices choose K i).length < K := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [rspKeptIndices_succ]
    by_cases h : i = N
    · subst i
      have hOld : N ∉ rspKeptIndices choose K N := by
        intro hN
        have := List.mem_range.mp ((List.mem_filter.mp (List.mem_of_mem_take hN)).1)
        omega
      by_cases hTake : (choose N && decide ((rspKeptIndices choose K N).length < K)) = true
      · rw [if_pos hTake]
        have hBoth := Bool.and_eq_true_iff.mp hTake
        have hCount := of_decide_eq_true hBoth.2
        simp [hBoth.1,hCount]
      · have hNo : ¬(choose N = true ∧ (rspKeptIndices choose K N).length < K) := by
          simpa only [Bool.and_eq_true_iff,decide_eq_true_eq] using hTake
        rw [if_neg hTake]
        simp [hOld,hNo]
    · have hj : i < N := by omega
      split
      · simpa [h] using ih hj
      · exact ih hj

/-- `SourcePacketsFit` bounds the exact decryption prefix consumed by
an arbitrary prover's first raw response. The second question consumes
at most nine bits. -/
theorem rspIndexedRequest_report_fit {S : QFHEScheme} {κ L bits packetSize data gates reports cap : ℕ}
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCap : reports ≤ cap) (hNine : 9 ≤ cap)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) :
    let req := rspIndexedRequest C₀ d modes coins i
    let pkt := rspAttemptFirstPacket req (coins i)
    (S.eval (packetEvaluationKey pkt) sourceCircuit.code (packetCiphertext pkt)).outW.length ≤ cap ∧
      (match req with | .test trial => trial.second.answerBits ≤ cap | .prepare _ => True) := by
  intro req pkt
  have hFrame : (req.first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 := by
    dsimp only [req,rspIndexedRequest,rspAttemptRequestAtCount]
    split
    · exact sourcePrepare_code_length _
    · exact sourceTest_first_code_length _
  constructor
  · let x := req.first.fixedCode (Question.frameWidth 9)
    let seed := coins i
    let key := S.gen κ L (List.ofFn seed.keygen)
    let coin : Qubits (S.encCoins κ x.length) := seed.encrypt ∘ Fin.cast (congrArg (S.encCoins κ) hFrame)
    have hCoin : List.ofFn coin = List.ofFn seed.encrypt := List.ofFn_congr (congrArg (S.encCoins κ) hFrame) _
    change (S.eval (packetEvaluationKey (tup [key.2,S.enc κ key.1 x (List.ofFn seed.encrypt)])) sourceCircuit.code
      (packetCiphertext (tup [key.2,S.enc κ key.1 x (List.ofFn seed.encrypt)]))).outW.length ≤ cap
    rw [packetEvaluationKey_tup,packetCiphertext_tup,← hCoin]
    exact (hPackets x hFrame seed.keygen coin).2.2.2.trans hCap
  · dsimp only [req,rspIndexedRequest,rspAttemptRequestAtCount]
    by_cases h : rspChoosePreparation C₀ modes.length d (coins i).keep = true
    · rw [if_pos h]
      trivial
    · rw [if_neg h]
      exact (sourceSecondQuestion_fits _).1.trans hNine

/-- A fixed request sequence decodes the same grouped log after clipping
original raw replies when the two consumed answer widths fit the cap. -/
theorem rspIndexedLog_clip {S : QFHEScheme} {κ L bits : ℕ}
    (code : Str) (C₀ d cap N : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (raw : ℕ → Str × Str)
    (hFirst : ∀ i < N, let pkt := rspAttemptFirstPacket (rspIndexedRequest C₀ d modes coins i) (coins i)
      (S.eval (packetEvaluationKey pkt) code (packetCiphertext pkt)).outW.length ≤ cap)
    (hSecond : ∀ i < N, match rspIndexedRequest C₀ d modes coins i with
      | .test trial => trial.second.answerBits ≤ cap
      | .prepare _ => True) :
    rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins (fun i => ((raw i).1.take cap,(raw i).2.take cap)) N =
      rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins raw N := by
  induction N with
  | zero => simp [rspIndexedLog,rspKeptIndices]
  | succ N ih =>
    rw [rspIndexedLog_succ, rspIndexedLog_succ, ih (fun i hi => hFirst i (by omega)) (fun i hi => hSecond i (by omega))]
    let log := rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins raw N
    let req := rspIndexedRequest C₀ d modes coins N
    have hReq : rspAttemptRequest C₀ d modes log (coins N) = req := by
      unfold log req rspAttemptRequest rspIndexedRequest
      congr 1
      simp [rspIndexedLog]
    unfold rspReplayAttempt
    rw [hReq]
    have h₁ : rspAttemptDecode (sourceFirstDecoder code) req (coins N) ((raw N).1.take cap) =
        rspAttemptDecode (sourceFirstDecoder code) req (coins N) (raw N).1 :=
      sourceFirstDecoder_take cap _ _ [] _ _ (hFirst N (by omega))
    dsimp only
    rw [h₁]
    cases h : req with
    | test trial =>
      have h₂ := hSecond N (Nat.lt_succ_self N)
      rw [show rspIndexedRequest C₀ d modes coins N = .test trial from h] at h₂
      simp only [rspRecordAttempt, Trial.acceptsReport_second_take trial cap _ _ h₂]
    | prepare axes => rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceIndexedAttemptPath


set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The native two-reply branch carries the exact verifier record and
state of the indexed request. The keep flag only selects its record
layout and has no effect on the original requested operations. -/
theorem nativeSourceLiteralAttempt_indexed {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) (i : Fin N)
    (out : NativeSourceAttemptRaw P i.val)
    (hRaw : raw i.val = (reply P.steps[2*i.val]? out.1, reply P.steps[2*i.val+1]? out.2))
    (p : List NativeSourcePublicRecord × QState P.n) :
    let choose := rspIndexedChoice C₀ modes.length d coins
    let kept := decide (i.val ∈ rspKeptIndices choose modes.length N)
    let req := rspIndexedRequest C₀ d modes coins i.val
    nativeSourceLiteralAttempt P i.val kept req decode (coins i.val) out p =
      (p.1 ++ [nativeSourceIndexedRecord decode C₀ d modes coins raw i.val],
        response P.steps[2*i.val+1]? req.secondMessage (sourceCipherAmplitude S κ L (2*i.val) •
          response P.steps[2*i.val]? (rspAttemptFirstPacket req (coins i.val)) p.2 out.1) out.2) := by
  intro choose kept req
  have hMembership := rspKeptIndices_mem_at choose modes.length i.isLt
  have hBranch : (if kept then RSPAttemptRequest.prepare (sourceRequestAxes req) else req) = req := by
    by_cases h : i.val ∈ rspKeptIndices choose modes.length N
    · obtain ⟨axes,hAxes⟩ := rspIndexedRequest_of_retained C₀ d N modes coins i.val h
      change req = .prepare axes at hAxes
      simp only [kept,decide_eq_true h,if_true,hAxes,sourceRequestAxes]
    · simp [kept,h]
  unfold nativeSourceLiteralAttempt
  dsimp only
  rw [hBranch]
  unfold nativeSourceIndexedRecord
  dsimp only
  rw [hRaw]
  change (p.1 ++ [(_,_,_)],_) = _
  have hPrepare (axes : SourceAxisRequest) (h : req = .prepare axes) : choose i.val = true := by
    by_contra! hNo
    have hFalse : rspChoosePreparation C₀ modes.length d (coins i.val).keep = false :=
      Bool.eq_false_of_not_eq_true hNo
    simp only [req,rspIndexedRequest,rspAttemptRequestAtCount,hFalse,Bool.false_eq_true,if_false] at h
    contradiction
  cases h : req with
  | test trial => rw [show rspIndexedRequest C₀ d modes coins i.val = .test trial from h]
  | prepare axes =>
    have hChoose := hPrepare axes h
    have hKept : (kept = true) ↔ (rspKeptIndices choose modes.length i.val).length < modes.length := by
      unfold kept
      rw [decide_eq_true_eq,hMembership,hChoose]
      simp
    rw [show rspIndexedRequest C₀ d modes coins i.val = .prepare axes from h]
    simp only [hKept,choose]

/-- Recover the original raw response pair at each completed attempt. -/
def nativeSourceRawArray (P : Prover) {N : ℕ} (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val)
    (i : ℕ) : Str × Str :=
  if h : i < N then (reply P.steps[2*i]? (out ⟨i,h⟩).1,reply P.steps[2*i+1]? (out ⟨i,h⟩).2) else ([],[])

private theorem cvqcPrivate9_foldl_paired_history {I A B : Type*} (step : I → B → B) (record : I → A)
    (l : List I) (p : List A × B) :
    l.foldl (fun st i => (st.1 ++ [record i],step i st.2)) p =
      (p.1 ++ l.map record,l.foldl (fun b i => step i b) p.2) := by
  induction l generalizing p with
  | nil => simp
  | cons i l ih => simp [ih,List.append_assoc]

/-- The original chronological path obtained from any source setup and
literal ciphertext/reply array has the exact recorded source history
and the actual live prover state through both replies per attempt. -/
theorem nativeSourceLiteralFold_eq_path {S : QFHEScheme} {κ L bits N : ℕ} (P : Prover)
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val) (ψ : QState P.n) :
    let coins := rspSourceSectionCoins setup cipher
    let req := rspIndexedRequest C₀ d modes coins
    let choose := rspIndexedChoice C₀ modes.length d coins
    let ret (i : ℕ) := decide (i ∈ rspKeptIndices choose modes.length N)
    let msg := rspSourceSectionMessages C₀ d modes setup cipher
    let path := sourceInitialAttemptArrayEquiv P N (fun i => out i)
    (List.finRange N).foldl (fun st i => nativeSourceLiteralAttempt P i.val (ret i.val) (req i.val) decode
      (rspAttemptCoinsFromSections (setup i) (cipher i)) (out i) st) ([],ψ) =
      ((List.finRange N).map (fun i => nativeSourceIndexedRecord decode C₀ d modes coins (nativeSourceRawArray P out) i.val),
       weightedAttemptPathState P msg (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ) := by
  intro coins req choose ret msg path
  let record (i : Fin N) := nativeSourceIndexedRecord decode C₀ d modes coins (nativeSourceRawArray P out) i.val
  let step (i : Fin N) (φ : QState P.n) := response P.steps[2*i.val+1]? (req i.val).secondMessage
    (sourceCipherAmplitude S κ L (2*i.val) •
      response P.steps[2*i.val]? (rspAttemptFirstPacket (req i.val) (coins i.val)) φ (out i).1) (out i).2
  have hStep (st : List NativeSourcePublicRecord × QState P.n) (i : Fin N) :
      nativeSourceLiteralAttempt P i.val (ret i.val) (req i.val) decode
        (rspAttemptCoinsFromSections (setup i) (cipher i)) (out i) st = (st.1 ++ [record i],step i st.2) := by
    rw [← rspSourceSectionCoins_fin setup cipher i]
    exact nativeSourceLiteralAttempt_indexed P decode C₀ d N modes coins (nativeSourceRawArray P out)
      i (out i) (by simp [nativeSourceRawArray,i.isLt]) st
  simp_rw [hStep]
  rw [cvqcPrivate9_foldl_paired_history]
  congr 1
  rw [weightedAttemptPathState_eq_initialArray]
  apply congrArg (fun step => (List.finRange N).foldl step ψ)
  funext φ i
  have hEven : msg (2*i.val) = rspAttemptFirstPacket (req i.val) (coins i.val) := by
    simp [msg,rspSourceSectionMessages,req,coins]
  have hOdd : msg (2*i.val+1) = (req i.val).secondMessage := by
    have hDiv : (2*i.val+1)/2 = i.val := by omega
    simp [msg,rspSourceSectionMessages,req,coins,hDiv]
  change step i φ = response P.steps[2*i.val+1]? (msg (2*i.val+1))
    (sourceCipherAmplitude S κ L (2*i.val) • response P.steps[2*i.val]? (msg (2*i.val)) φ (out i).1) (out i).2
  rw [hEven,hOdd]

/-- All-real retained windows, with no postselection rescaling, are the
same sum over original cipher tapes and chronological native prover paths. -/
theorem nativeSourceCoreWindowPaths_attemptPath {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (base : Fin N → RSPAttemptCipherCoins S κ L) (ψ : QState P.n) :
    let coins := rspSourceSectionCoins setup base
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length N
    let req := rspIndexedRequest C₀ d modes coins
    let axes k := sourceRequestAxes (req (windows.before[k]?.getD ([],0)).2)
    nativeSourceCoreWindowPaths P S κ L windows decode (fun i _ => req i) (fun k _ => axes k) ψ =
      ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L,
        ∑ path : AttemptPath P 0 N,
          let out := (sourceInitialAttemptArrayEquiv P N).symm path
          let record (i : Fin N) := nativeSourceIndexedRecord decode C₀ d modes (rspSourceSectionCoins setup cipher)
            (nativeSourceRawArray P out) i.val
          Finsupp.single ((List.finRange N).map record,
            weightedAttemptPathState P (rspSourceSectionMessages C₀ d modes setup cipher)
              (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ) 1 := by
  intro coins choose windows req axes
  rw [nativeSourceCoreWindowPaths_literalArray P C₀ d N modes coins setup decode ψ]
  apply Finset.sum_congr rfl
  intro cipher _
  let equiv := sourceInitialAttemptArrayEquiv P N
  let f (path : AttemptPath P 0 N) : NativeSourceKetHistory P.n 0 :=
    Finsupp.single ((List.finRange N).map (fun i => nativeSourceIndexedRecord decode C₀ d modes
      (rspSourceSectionCoins setup cipher) (nativeSourceRawArray P (equiv.symm path)) i.val),
      weightedAttemptPathState P (rspSourceSectionMessages C₀ d modes setup cipher)
        (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ) 1
  change _ = ∑ path, f path
  rw [← equiv.sum_comp f]
  apply Finset.sum_congr rfl
  intro out _
  have hReq := rspIndexedRequest_sections C₀ d modes setup base cipher
  have hKeep := rspIndexedChoice_sections C₀ modes.length d setup base cipher
  dsimp only [f]
  rw [equiv.symm_apply_apply]
  change Finsupp.single ((List.finRange N).foldl (fun st i => nativeSourceLiteralAttempt P i.val
    (decide (i.val ∈ rspKeptIndices (rspIndexedChoice C₀ modes.length d (rspSourceSectionCoins setup base)) modes.length N))
    (rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup base) i.val) decode
    (rspAttemptCoinsFromSections (setup i) (cipher i)) (out i) st) ([],ψ)) (1 : ℝ) = _
  rw [hReq,hKeep,nativeSourceLiteralFold_eq_path P decode C₀ d modes setup cipher out ψ]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeCanonicalAttempt


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The private formatter reads the two original raw rows on the
canonical attempt block. Its classical output is independent of the
incoming quantum state and neither raw reply row changes. -/
theorem nativeSourceTapeCanonicalFormatted_run {S : QFHEScheme} {κ level bits cap t size : ℕ}
    {f : Str → Str} (P : Prover) (k i : ℕ) (request : RSPAttemptRequest)
    (coins : RSPAttemptCoins S κ level bits)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (w : Template ((nativeOriginalSourceStep P k i false).outW.length+
      (nativeOriginalSourceStep P k i true).outW.length))
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) (hFit : size ≤ cap) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    let stage : NativeSourceRecordedStage (nativeSourceWidth P.n k) _ := nativeSourceProgramStage M L w hTime hCap
    let C := nativeSourceFixedAttempt P k i request coins F B ++ stage.circuit
    ∀ output : Qubits r → Qubits s → Qubits size,
      (∀ u v, f (instantiate (nativeSourceAttemptRawPair work u v ∘ L.source) w) = List.ofFn (output u v)) →
      ∃ record : Qubits r → Qubits s → Qubits (nativeSourceAttemptTapeWidth r s work),
        (∀ u v, record u v ∘ F = u ∧ record u v ∘ B = v ∧
          record u v ∘ markedProgramRecordPorts M L hFit = output u v) ∧
        (∀ u v j, j ∉ Set.range L.work → record u v j = nativeSourceAttemptRawPair work u v j) ∧
        ∀ ψ : QState (nativeSourceWidth P.n k),
          runLayered C (withPacket ψ a) = ∑ u : Qubits r, ∑ v : Qubits s,
            withPacket (response (some next) request.secondMessage
              (response (some first) (rspAttemptFirstPacket request coins) ψ u) v) (record u v) := by
  intro first next r s work L F B a stage C output hOutput
  let widths := nativeSourceAttemptSlices r s work
  let record (u : Qubits r) (v : Qubits s) := stage.next (nativeSourceAttemptRawPair work u v) ()
  have hZero (u : Qubits r) (v : Qubits s) (j : Fin work) :
      nativeSourceAttemptRawPair work u v (L.work j) = false :=
    (nativeSourceAttemptRawPair_outside work u v 5 (by decide) (by decide) j).trans
      (nativeSourceAttemptSeed_blank r s work 5 (by decide) j)
  refine ⟨record,?_,?_,?_⟩
  · intro u v
    have hRecord := nativeSourceProgramStage_record (n := nativeSourceWidth P.n k) M L w hTime hCap
      (nativeSourceAttemptRawPair work u v) (hZero u v) hFit (output u v) (hOutput u v)
    refine ⟨?_,?_,hRecord.1⟩
    · funext j
      exact (hRecord.2 (F j) (nativeSourceTapeSlice_off widths (by decide : (0 : Fin 6) ≠ 5) j)).trans
        (congrFun (nativeSourceAttemptRawPair_first work u v) j)
    · funext j
      exact (hRecord.2 (B j) (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 5) j)).trans
        (congrFun (nativeSourceAttemptRawPair_second work u v) j)
  · intro u v
    exact (nativeSourceProgramStage_record (n := nativeSourceWidth P.n k) M L w hTime hCap
      (nativeSourceAttemptRawPair work u v) (hZero u v) hFit (output u v) (hOutput u v)).2
  · intro ψ
    exact nativeSourceTapeFormattedAttempt_run P k i request coins M L w F B a
      (nativeSourceAttemptSeed_blank r s work 0 (by decide))
      (nativeSourceAttemptSeed_blank r s work 1 (by decide))
      (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 0))
      (nativeSourceAttemptSeed_blank r s work 5 (by decide))
      (nativeSourceTapeSlice_off widths (by decide : (5 : Fin 6) ≠ 0))
      (nativeSourceTapeSlice_off widths (by decide : (5 : Fin 6) ≠ 1)) hTime hCap ψ

/-- The original source test template uses the two canonical raw
rows and only fixed nonchallenged verifier advice. -/
def nativeSourceCanonicalVoteTemplate {S : QFHEScheme} {κ level bits : ℕ}
    (r s : ℕ) (coins : RSPAttemptCoins S κ level bits) (code : Str) : Template (r+s) :=
  let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
  let secret := (S.gen κ level (List.ofFn coins.keygen)).1
  let message := rspAttemptFirstPacket (.test trial) coins
  nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message
    (nativeSourceAttemptFirstTemplate r s) (nativeSourceAttemptSecondTemplate r s)

/-- The fixed test stage stores the actual original vote for both
raw replies, including on first-round or second-round omitted steps. -/
theorem nativeSourceTapeCanonicalVote_run {S : QFHEScheme} {κ level bits cap t : ℕ}
    {f : Str → Str} (P : Prover) (k i : ℕ) (coins : RSPAttemptCoins S κ level bits) (code : Str)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hf : ∀ {q : ℕ} (u v : Template q) (z : Qubits q),
      let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.test trial) coins
      f (instantiate z (nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v)) =
        [trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate z u)) (instantiate z v)]) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
    let request := RSPAttemptRequest.test trial
    let w := nativeSourceCanonicalVoteTemplate r s coins code
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    ∀ (_hTime : M.time.eval w.length ≤ t) (_hCap : w.length+t*pushMax M.tm.m ≤ cap) (hFit : 1 ≤ cap),
      let vote := markedProgramRecordPorts M L hFit 0
      let C := nativeSourceFixedAttempt P k i request coins F B ++
        Steane.embedCircuit (packetWire (nativeSourceWidth P.n k) _) (programCircuit M cap t L w)
      ∃ record : Qubits r → Qubits s → Qubits (nativeSourceAttemptTapeWidth r s work),
        (∀ u v, record u v ∘ F = u ∧ record u v ∘ B = v ∧
          record u v vote = trial.acceptsReport
            (rspAttemptDecode (sourceFirstDecoder code) request coins (List.ofFn u)) (List.ofFn v)) ∧
        (∀ u v j, record u v (nativeSourceAttemptAnswer r s work j) = false) ∧
        ∀ ψ : QState (nativeSourceWidth P.n k),
          runLayered C (withPacket ψ a) = ∑ u : Qubits r, ∑ v : Qubits s,
            withPacket (response (some next) request.secondMessage
              (response (some first) (rspAttemptFirstPacket request coins) ψ u) v) (record u v) := by
  intro first next r s trial request w work L F B a hTime hCap hFit vote C
  let output (u : Qubits r) (v : Qubits s) : Qubits 1 := fun _ => trial.acceptsReport
    (rspAttemptDecode (sourceFirstDecoder code) request coins (List.ofFn u)) (List.ofFn v)
  have hOutput (u : Qubits r) (v : Qubits s) :
      f (instantiate (nativeSourceAttemptRawPair work u v ∘ L.source) w) = List.ofFn (output u v) := by
    let z := nativeSourceAttemptRawPair work u v
    have hRaw₁ : instantiate (z ∘ L.source) (nativeSourceAttemptFirstTemplate r s) = List.ofFn u := by
      rw [nativeSourceAttemptFirstTemplate_value, nativeSourceAttemptRawPair_first]
    have hRaw₂ : instantiate (z ∘ L.source) (nativeSourceAttemptSecondTemplate r s) = List.ofFn v := by
      rw [nativeSourceAttemptSecondTemplate_value, nativeSourceAttemptRawPair_second]
    have hActual := hf (nativeSourceAttemptFirstTemplate r s) (nativeSourceAttemptSecondTemplate r s) (z ∘ L.source)
    rw [hRaw₁,hRaw₂] at hActual
    change f (instantiate (z ∘ L.source) w) = _ at hActual
    simpa only [List.ofFn_succ,List.ofFn_zero,output] using hActual
  obtain ⟨record,hRead,hKeeps,hRun⟩ := nativeSourceTapeCanonicalFormatted_run P k i request coins M w hTime hCap hFit output hOutput
  refine ⟨record,fun u v => ⟨(hRead u v).1,(hRead u v).2.1,congrFun (hRead u v).2.2 0⟩,?_,hRun⟩
  intro u v j
  exact (hKeeps u v (nativeSourceAttemptAnswer r s work j)
    (nativeSourceTapeSlice_off (nativeSourceAttemptSlices r s work) (by decide : (2 : Fin 6) ≠ 5) j)).trans
    ((nativeSourceAttemptRawPair_outside work u v 2 (by decide) (by decide) j).trans
      (nativeSourceAttemptSeed_blank r s work 2 (by decide) j))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- The finite branches of a placed source call include its original
raw replies and any reconstructed label recorded on its private tape. -/
structure NativeSourceLocalCall (before after tape : ℕ) where
  Report : Type
  finiteReport : Fintype Report
  input : Fin before ↪ Fin after
  circuit : Layered (after+tape)
  seed : Qubits tape
  guard : Qubits tape → Bool
  record : Report → Qubits tape
  ket : Report → QState before → QState after
  distinct : Function.Injective record
  replay : ∀ ψ : QState before,
    letI := finiteReport
    markedHistoryFiber (fun x => guard (x ∘ packetWire after tape)) true
      (runLayered circuit (withPacket (Steane.onRegister input ψ) seed)) =
      ∑ r, withPacket (ket r ψ) (record r)

namespace NativeSourceLocalCall

variable {before after size m tape : ℕ}

/-- Package the original two raw responses and an intervening recorded
label in the order used by the full retained branch sum. -/
noncomputable def ofTripleReport (input : Fin before ↪ Fin after) (C : Layered (after+size))
    (seed : Qubits size) (guard : Qubits size → Bool)
    {R V S : Type} [Fintype R] [Fintype V] [Fintype S] (record : R × V × S → Qubits size)
    (ket : R × V × S → QState before → QState after) (distinct : Function.Injective record)
    (replay : ∀ ψ : QState before,
      markedHistoryFiber (fun x => guard (x ∘ packetWire after size)) true (runLayered C (withPacket (Steane.onRegister input ψ) seed)) =
        ∑ r : R, ∑ v : V, ∑ s : S, withPacket (ket (r,v,s) ψ) (record (r,v,s))) :
    NativeSourceLocalCall before after size where
  Report := R × V × S
  finiteReport := inferInstance
  input := input
  circuit := C
  seed := seed
  guard := guard
  record := record
  ket := ket
  distinct := distinct
  replay ψ := by
    rw [replay ψ,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]

/-- A real retained response needs no quantum extraction after the
two original replies. Place its local circuit and states on the
retained chart with fresh zero spectators. -/
noncomputable def grow (T : NativeSourceLocalCall before after size) (e : Fin after ↪ Fin m) :
    NativeSourceLocalCall before m size where
  Report := T.Report
  finiteReport := T.finiteReport
  input := T.input.trans e
  circuit := Steane.embedCircuit (sourceTapeChartPlacement e size) T.circuit
  seed := T.seed
  guard := T.guard
  record := T.record
  ket := fun r ψ => Steane.onRegister e (T.ket r ψ)
  distinct := T.distinct
  replay ψ := by
    let _ := T.finiteReport
    have h := nativeSourceTapeChartPlacement_guarded_run e T.circuit T.seed (Steane.onRegister T.input ψ)
      (fun x => T.guard (x ∘ packetWire after size)) T.record (fun r => T.ket r ψ) (T.replay ψ)
    have hTape (x : Qubits (m+size)) : (x ∘ sourceTapeChartPlacement e size) ∘ packetWire after size = x ∘ packetWire m size :=
      funext fun j => congrArg x (sourceTapeChartPlacement_history e j)
    simp only [hTape,Steane.onRegister_comp] at h
    exact h

private theorem cvqcPrivate11_onRegister_restrict {n m : ℕ} (f : Fin n ↪ Fin m) (ψ : QState n) :
    (fun q => Steane.onRegister f ψ (Steane.replaceBits f (fun _ => false) q)) = ψ := by
  funext q
  have hClean : Steane.outsideZero f (Steane.replaceBits f (fun _ => false) q) := by
    intro j hj
    exact Steane.replaceBits_outside f _ q j hj
  simp only [Steane.onRegister,hClean,if_true]
  exact congrArg ψ (funext fun j => Steane.replaceBits_inside f _ q j)

/-- Place a complete local attempt and its new live chart into the
common arena. The only tape writes are in the attempt's allocation. -/
noncomputable def placed (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) : NativeSourceRecordedStage m tape :=
  let live := sourceTapeChartPlacement chart size
  let slot := nativeSourceTapeSlicePlacement m dst
  { Report := T.Report
    finiteReport := T.finiteReport
    circuit := Steane.embedCircuit slot (Steane.embedCircuit live T.circuit)
    guard := fun x => T.guard ((x ∘ packetWire m tape) ∘ dst)
    next := fun a r => Steane.replaceBits dst a (T.record r)
    state := fun _ r φ => Steane.onRegister chart
      (T.ket r (fun q => φ (Steane.replaceBits (T.input.trans chart) (fun _ => false) q))) }

theorem placed_replay (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) (a : Qubits tape) (hSeed : a ∘ dst = T.seed)
    (ψ : QState before) :
    let s := T.placed chart dst
    let φ := Steane.onRegister (T.input.trans chart) ψ
    letI := s.finiteReport
    markedHistoryFiber s.guard true (runLayered s.circuit (withPacket φ a)) =
      ∑ r : s.Report, withPacket (s.state a r φ) (s.next a r) := by
  intro s φ
  let _ := T.finiteReport
  have hLocal := T.replay ψ
  have hReplay := nativeSourceTapePlacedStage_guarded_run chart dst T.circuit a (Steane.onRegister T.input ψ)
    (fun x => T.guard (x ∘ packetWire after size)) T.record (fun r => T.ket r ψ) (by simpa only [hSeed] using hLocal)
  have hGuard (x : Qubits (m+tape)) :
      ((x ∘ nativeSourceTapeSlicePlacement m dst) ∘ sourceTapeChartPlacement chart size) ∘ packetWire after size =
        (x ∘ packetWire m tape) ∘ dst := by
    funext j
    change x (nativeSourceTapeSlicePlacement m dst (sourceTapeChartPlacement chart size (packetWire after size j))) = _
    rw [sourceTapeChartPlacement_history,nativeSourceTapeSlicePlacement_packet]
    rfl
  simp only [hGuard] at hReplay
  rw [Steane.onRegister_comp T.input chart ψ] at hReplay
  change _ = ∑ r : T.Report, withPacket (Steane.onRegister chart
    (T.ket r (fun q => Steane.onRegister (T.input.trans chart) ψ
      (Steane.replaceBits (T.input.trans chart) (fun _ => false) q)))) (Steane.replaceBits dst a (T.record r))
  rw [cvqcPrivate11_onRegister_restrict]
  exact hReplay

theorem placed_keeps_slice (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) (a : Qubits tape) (r : T.Report)
    {w : ℕ} (other : Fin w ↪ Fin tape) (hOther : ∀ j, other j ∉ Set.range dst) :
    (T.placed chart dst).next a r ∘ other = a ∘ other :=
  funext (fun j => Steane.replaceBits_outside dst a (T.record r) (other j) (hOther j))

theorem placed_reads_own_slice (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) (a : Qubits tape) (r : T.Report) :
    (T.placed chart dst).next a r ∘ dst = T.record r :=
  funext (Steane.replaceBits_inside dst a (T.record r))

theorem placed_output (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) (a : Qubits tape) (r : T.Report)
    (ψ : QState before) :
    (T.placed chart dst).state a r (Steane.onRegister (T.input.trans chart) ψ) = Steane.onRegister chart (T.ket r ψ) := by
  change Steane.onRegister chart (T.ket r (fun q => Steane.onRegister (T.input.trans chart) ψ
    (Steane.replaceBits (T.input.trans chart) (fun _ => false) q))) = _
  rw [cvqcPrivate11_onRegister_restrict]

end NativeSourceLocalCall

/-- Each original chronological call uses its already allocated tape
slice and live chart. The next attempt starts with its own unchanged
seed, on the exact grown output chart of the preceding call. -/
theorem nativeSourceOrderedCalls_replays (N m tape : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hChart : ∀ i, (T i).input.trans (chart i.succ) = chart i.castSucc)
    (hSeparate : ∀ i j, i ≠ j → ∀ q, slot i q ∉ Set.range (slot j))
    (a : Qubits tape) (hSeed : ∀ i, a ∘ slot i = (T i).seed) (ψ : QState (live 0)) :
    NativeSourceRecordedStage.ReplaysState (List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))) a
      (Steane.onRegister (chart 0) ψ) := by
  induction N generalizing a with
  | zero => trivial
  | succ N ih =>
    rw [List.ofFn_succ]
    let W := T 0
    let e := chart (0 : Fin (N+1)).succ
    let b := slot 0
    let s := W.placed e b
    let ψ₀ : QState (live (0 : Fin (N+1)).castSucc) := ψ
    let φ := Steane.onRegister (chart 0) ψ
    let tail := List.ofFn (fun i : Fin N => (T i.succ).placed (chart i.succ.succ) (slot i.succ))
    change NativeSourceRecordedStage.ReplaysState (s::tail) a φ
    have hEmbed : W.input.trans e = chart 0 := hChart 0
    have hState : φ = Steane.onRegister (W.input.trans e) ψ₀ :=
      (congrArg (fun f : Fin (live (0 : Fin (N+1)).castSucc) ↪ Fin m => Steane.onRegister f ψ₀) hEmbed).symm
    refine ⟨?_,?_⟩
    · rw [hState]
      exact W.placed_replay e b a (hSeed 0) ψ₀
    · intro r
      let z := s.next a r
      change NativeSourceRecordedStage.ReplaysState tail z (s.state a r φ)
      have hOutput : s.state a r φ = Steane.onRegister e (W.ket r ψ₀) :=
        (congrArg (s.state a r) hState).trans (W.placed_output e b a r ψ₀)
      rw [hOutput]
      have hTailSeed (i : Fin N) : z ∘ slot i.succ = (T i.succ).seed :=
        (W.placed_keeps_slice e b a r (slot i.succ) (hSeparate i.succ 0 (Fin.succ_ne_zero i))).trans (hSeed i.succ)
      exact ih (fun i => live i.succ) (fun i => width i.succ) (fun i => T i.succ)
        (fun i => chart i.succ) (fun i => slot i.succ) (fun i => hChart i.succ)
        (fun i j h => hSeparate i.succ j.succ (fun he => h (Fin.succ_inj.mp he))) z hTailSeed (W.ket r ψ₀)

theorem nativeSourceOrderedCalls_protect_guards (N m tape : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hSeparate : ∀ i j, i ≠ j → ∀ q, slot i q ∉ Set.range (slot j)) :
    (List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))).Pairwise fun u v =>
      ∀ l ∈ v.circuit, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.guard (Function.update x j b) = u.guard x := by
  rw [List.pairwise_ofFn]
  intro i j hij l hl g hg k hk x b
  apply congrArg (T i).guard
  funext q
  apply Function.update_of_ne
  intro he
  have hOff := hSeparate i j (ne_of_lt hij) q
  exact nativeSourceTapePlacedStage_preserves_unallocated (chart j.succ) (slot j) (T j).circuit
    (slot i q) hOff l hl g hg (he ▸ hk)

private theorem cvqcPrivate11_recordedStage_read_preserved {m tape : ℕ} {A : Type*} (ss : List (NativeSourceRecordedStage m tape))
    (read : Qubits tape → A) (hKeep : ∀ s ∈ ss, ∀ a r, read (s.next a r) = read a)
    (p : NativeSourceRecordedStage.Path ss) (a : Qubits tape) (ψ : QState m) :
    read (NativeSourceRecordedStage.outputs ss p a ψ).1 = read a := by
  induction ss generalizing a ψ with
  | nil => rfl
  | cons s ss ih =>
    rcases p with ⟨r,p⟩
    change read (NativeSourceRecordedStage.outputs ss p (s.next a r) (s.state a r ψ)).1 = read a
    rw [ih (fun t ht => hKeep t (List.mem_cons_of_mem _ ht)) p]
    exact hKeep s List.mem_cons_self a r

/-- The complete original raw paths remain distinct after all stages.
Each stage's own recorded value is recoverable from its reserved cells. -/
theorem nativeSourceOrderedCalls_records_distinct (N m tape : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hSeparate : ∀ i j, i ≠ j → ∀ q, slot i q ∉ Set.range (slot j)) (a : Qubits tape) (ψ : QState m) :
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))
    Function.Injective (fun p => (NativeSourceRecordedStage.outputs ss p a ψ).1) := by
  induction N generalizing a ψ with
  | zero =>
    intro ss p q _
    exact Subsingleton.elim (show Unit from p) (show Unit from q)
  | succ N ih =>
    let W := T 0
    let e := chart (0 : Fin (N+1)).succ
    let b := slot 0
    let s := W.placed e b
    let tail := List.ofFn (fun i : Fin N => (T i.succ).placed (chart i.succ.succ) (slot i.succ))
    change Function.Injective (fun p : NativeSourceRecordedStage.Path (List.ofFn (fun i =>
      (T i).placed (chart i.succ) (slot i))) => (NativeSourceRecordedStage.outputs _ p a ψ).1)
    rw [List.ofFn_succ]
    rintro ⟨r,p⟩ ⟨r',q⟩ h
    change (NativeSourceRecordedStage.outputs tail p (s.next a r) (s.state a r ψ)).1 =
      (NativeSourceRecordedStage.outputs tail q (s.next a r') (s.state a r' ψ)).1 at h
    have hKept (v : NativeSourceRecordedStage m tape) (hv : v ∈ tail) (c : Qubits tape) (z : v.Report) :
        v.next c z ∘ b = c ∘ b := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact (T j.succ).placed_keeps_slice _ _ _ _ b (hSeparate 0 j.succ (Fin.succ_ne_zero j).symm)
    have hFirst (r : s.Report) (p : NativeSourceRecordedStage.Path tail) :
        (NativeSourceRecordedStage.outputs tail p (s.next a r) (s.state a r ψ)).1 ∘ b = W.record r :=
      (cvqcPrivate11_recordedStage_read_preserved tail (fun c => c ∘ b) hKept p _ _).trans (W.placed_reads_own_slice e b a r)
    have hr : r = r' := W.distinct ((hFirst r p).symm.trans ((congrArg (fun c => c ∘ b) h).trans (hFirst r' q)))
    subst r'
    have hTail := ih (fun i => live i.succ) (fun i => width i.succ) (fun i => T i.succ)
      (fun i => chart i.succ) (fun i => slot i.succ)
      (fun i j he => hSeparate i.succ j.succ (fun hj => he (Fin.succ_inj.mp hj))) (s.next a r) (s.state a r ψ)
    exact Prod.ext rfl (hTail h)

/-- The complete circuit on the ordered source tape has the original
Born sum through a physical continuation. The phase checks can be
deferred through that continuation while it reads the raw tape. -/
theorem nativeSourceOrderedCalls_event (N m : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m)
    (hChart : ∀ i, (T i).input.trans (chart i.succ) = chart i.castSucc)
    (ψ : QState (live 0)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun i => (T i).seed)
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))
    let φ := Steane.onRegister (chart 0) ψ
    ∀ (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool),
      (∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire m tape j)) →
      (∑ x : Qubits (m+tape), if ss.all (fun s => s.guard x) && accept x then
        ‖runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket φ a) x‖^2 else 0) =
        ∑ p : NativeSourceRecordedStage.Path ss, let out := NativeSourceRecordedStage.outputs ss p a φ
          ∑ x, if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0 := by
  intro tape slot a ss φ W accept hW
  have hApart (i j : Fin N) := nativeSourceTapeSlice_off width (i := i) (j := j)
  have hReplay := nativeSourceOrderedCalls_replays N m tape live width T chart slot hChart hApart a
    (nativeSourceTapeSeed_slice width (fun i => (T i).seed)) ψ
  have hProtection := nativeSourceOrderedCalls_protect_guards N m tape live width T chart slot hApart
  have hDistinct := nativeSourceOrderedCalls_records_distinct N m tape live width T chart slot hApart a φ
  have hKey (l : List (Instr (m+tape))) (hl : l ∈ W) (g : Instr (m+tape)) (hg : g ∈ l)
      (k : Fin (m+tape)) (hk : historyMixingWire g = some k) (x : Qubits (m+tape)) (b : Bool) :
      Function.update x k b ∘ packetWire m tape = x ∘ packetWire m tape := by
    funext j
    apply Function.update_of_ne
    intro he
    exact hW l hl g hg j (he ▸ hk)
  have hGuard (s : NativeSourceRecordedStage m tape) (hs : s ∈ ss) (l : List (Instr (m+tape))) (hl : l ∈ W)
      (g : Instr (m+tape)) (hg : g ∈ l) (k : Fin (m+tape)) (hk : historyMixingWire g = some k)
      (x : Qubits (m+tape)) (b : Bool) : s.guard (Function.update x k b) = s.guard x := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact congrArg (fun c => (T i).guard (c ∘ slot i)) (hKey l hl g hg k hk x b)
  exact NativeSourceRecordedStage.circuit_event_with_terminal ss a φ hReplay hProtection id hDistinct W accept hGuard hKey

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeRetainedWord


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- After the selected first response, apply its actual native marked
extraction and chosen physical word on the live chart. The recorded
answer then leaves the chart before its reserved second reply. -/
def nativeSourceTapeRetainedWord {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (word : Layered (regularTagWidth n)) (answer : Fin 9 ↪ Fin tape)
    (dst : Fin (reentryResponseStep B anchor []).outW.length ↪ Fin tape) :
    Layered (regularTagWidth n+tape) :=
  Steane.embedCircuit (coreWire (regularTagWidth n) tape) (nativeMarkedExtraction B anchor ++ word) ++
    ((nativeSourceTapeReentryLayout n tape answer).moveLabel ++
      nativeSourceFixedReply (reentryResponseStep B anchor []) [] dst)

/-- The original extracted register and every protected earlier record
give all the exact unnormalized selected-word kets after the true
second response. The same continuation applies to both ciphertexts. -/
theorem nativeSourceTapeRetainedWord_run {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (word : Layered (regularTagWidth n)) (answer : Fin 9 ↪ Fin tape)
    (dst : Fin (reentryResponseStep B anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (hAnswer : ∀ j, a (answer j) = false) (hDst : ∀ j, a (dst j) = false)
    (hApart : ∀ j, dst j ∉ Set.range answer) (ψ : QState n) :
    let φ := runLayered word (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ))
    runLayered (nativeSourceTapeRetainedWord B anchor word answer dst)
      (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) =
      ∑ v : Qubits 9, ∑ raw : Qubits B.outW.length,
        withPacket (nativeMarkedSecondLinear B anchor [] raw (retainedRecordedKet v φ ∘ retainedLayoutBasis n))
          (Steane.replaceBits dst (Steane.replaceBits answer a v) (reentryResponseReport B anchor [] raw)) := by
  intro φ
  let c := nativeMarkedExtraction B anchor ++ word
  let d := (nativeSourceTapeReentryLayout n tape answer).moveLabel ++
    nativeSourceFixedReply (reentryResponseStep B anchor []) [] dst
  let p := coreWire (regularTagWidth n) tape
  have hExtraction : runLayered c (Steane.onRegister (regularTagInputWire n) ψ) = φ := by
    unfold c
    rw [show ∀ W V : Layered (regularTagWidth n), ∀ u : QState (regularTagWidth n),
      runLayered (W++V) u = runLayered V (runLayered W u) from fun _ _ _ => List.foldl_append ..,
      nativeMarkedExtraction_apply]
  change runLayered (Steane.embedCircuit p c ++ d) (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) = _
  rw [show ∀ U W : Layered (regularTagWidth n+tape), ∀ σ : QState (regularTagWidth n+tape),
      runLayered (U++W) σ = runLayered W (runLayered U σ) from fun _ _ _ => List.foldl_append ..,
    withPacket_embed,hExtraction]
  exact nativeSourceTapeReconstructedSecond_run B anchor [] answer dst a hAnswer hDst hApart φ

/-- Read the actual two phase guard wires in their native order. -/
def nativeSourceAcceptedPhaseBits : Qubits 2 := fun i => decide (i.val = 1)

theorem nativeSourceAcceptedPhaseBits_iff {m : ℕ} (x : Qubits (m+2)) :
    x ∘ packetWire m 2 = nativeSourceAcceptedPhaseBits ↔
      x (packetWire m 2 0) = false ∧ x (packetWire m 2 1) = true := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨hControl,hOutcome⟩
    funext i
    fin_cases i
    · exact hControl
    · exact hOutcome

/-- The exact phase amplitudes on the successful raw history form one
retained ket with its original two stored guard bits. This equality
includes the cryptographic branch amplitude and vanishes on every
other recorded history. -/
theorem nativeSourcePhaseGuard_project {n tape : ℕ} (a : Qubits tape) (ψ : QState n)
    (χ : QState (n+tape+2)) (c : ℂ)
    (hSupport : ∀ x : Qubits (n+tape+2),
      (x ∘ coreWire (n+tape) 2) ∘ packetWire n tape ≠ a → χ x = 0)
    (hAmplitude : ∀ x : Qubits (n+tape+2),
      (x ∘ coreWire (n+tape) 2) ∘ packetWire n tape = a →
        x (packetWire (n+tape) 2 0) = false → x (packetWire (n+tape) 2 1) = true →
        c * χ x = ψ ((x ∘ coreWire (n+tape) 2) ∘ coreWire n tape)) :
    c • markedHistoryFiber (fun x => x ∘ packetWire (n+tape) 2) nativeSourceAcceptedPhaseBits χ =
      withPacket (n := n+tape) (packet := 2) (withPacket ψ a) nativeSourceAcceptedPhaseBits := by
  funext x
  by_cases hg : x ∘ packetWire (n+tape) 2 = nativeSourceAcceptedPhaseBits
  · obtain ⟨hControl,hOutcome⟩ := (nativeSourceAcceptedPhaseBits_iff x).mp hg
    by_cases ha : (x ∘ coreWire (n+tape) 2) ∘ packetWire n tape = a
    · simpa only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul,withPacket,if_pos hg,if_pos ha] using
        hAmplitude x ha hControl hOutcome
    · simp only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul,withPacket,if_pos hg,if_neg ha,hSupport x ha,mul_zero]
  · simp only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul,withPacket,if_neg hg,mul_zero]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeSecurity


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- The encrypted comparison on the full placed source chart includes
all preparation gates, earlier protected histories, the original
challenged response, and the physical transcript-aware continuation. -/
noncomputable def nativePlacedSourceWordValue {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : PublicSourceResidualWord → Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (answer : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (word : PublicSourceResidualWord) (q : Question 9) : ℝ :=
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ e : Qubits (S.encCoins κ (Question.frameWidth 9)),
      nativePublicSourceBranchValue first prep core sink K C (body word) answer keys.2
        (S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn e))

/-- The polynomial comparison budget on the actual live chart depends
on circuit gates and protected wire counts. The raw report contributes
one copy gate per measured position. -/
theorem nativePlacedSourceAdversary_size_le {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (answer : Fin ((nativePublicSourceBase first prep core sink).dataSize K C)) (p q : Question 9)
    (hp : p.jointSize ≤ 3) (hq : q.jointSize ≤ 3) :
    let T := nativePublicSourceBase first prep core sink
    let reply := true :: p.fixedCode (Question.frameWidth 9) ++ q.fixedCode (Question.frameWidth 9)
    (T.publicCpaProver K C (publicReplyContinuation (first.outW.map core) body) answer reply).size ≤
      2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
      numInstr body+first.outW.length+numInstr (responseAny T.first K C)+1 := by
  intro T reply
  let out := first.outW.map core
  let cont := publicReplyContinuation out body
  have hPrep : numInstr T.prepare = numInstr prep :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hReply : reply.length = 1+2*Question.frameWidth 9 := by
    simp only [reply,List.length_cons,List.length_append,sourceQuestion_frame_length _ hp,sourceQuestion_frame_length _ hq]
    omega
  have hCont : numInstr cont ≤ first.outW.length+numInstr body := by
    have hAppend {d : ℕ} (a b : Layered d) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    let copy : Layered (T.dataSize K C) := Steane.embedCircuit (coreWire (m+out.length) (T.packetSize K C))
      (copyReport (Function.Embedding.refl _) out)
    change numInstr (copy ++ body) ≤ _
    rw [hAppend,show numInstr copy = numInstr (copyReport (Function.Embedding.refl _) out) from
      NativeRoutedLookup.embedCircuit_numInstr _ _]
    have h := copyReport_numInstr_le (Function.Embedding.refl _) out
    simpa only [out,List.length_map] using Nat.add_le_add_right h (numInstr body)
  have hSize := T.publicCpaProver_size_le K C cont answer reply
  change _ ≤ 2*(T.dataSize K C+reply.length)+2*(K+C)+reply.length+
    numInstr T.prepare+numInstr cont+numInstr (responseAny T.first K C)+1 at hSize
  change (T.publicCpaProver K C cont answer reply).size ≤ _
  omega

/-- Each signed word compares the same placed continuation for the two
messages. Summing over the raw histories is inside that single IND-CPA
experiment, including when earlier phase guards are deferred. -/
theorem nativePlacedSourceResidual_abs_le {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : PublicSourceResidualWord → Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (answer : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (axes : SourceAxisRequest) (reference : Question 9) (hRef : reference.jointSize ≤ 3) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ word, let T := nativePublicSourceBase first prep core sink
      (2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
        numInstr (body word)+first.outW.length+numInstr (responseAny T.first K C)+1 : ℕ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtected : ∀ word l, l ∈ body word → ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ r : Fin (first.outW.map core).length,
        coreWire (m+(first.outW.map core).length)
          ((nativePublicSourceBase first prep core sink).packetSize K C)
          (packetWire m (first.outW.map core).length r) ≠ j) :
    |publicSourceResidualScore (nativePlacedSourceWordValue S κ L K C first prep core sink body answer) axes reference| ≤ 20*η := by
  apply publicSourceResidualScore_abs_le _ axes reference η hRef
  intro w p q hp hq
  let select (b : Bool) := if b then q else p
  have hSelect (b : Bool) : (select b).jointSize ≤ 3 := by cases b <;> assumption
  have hFits (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((select b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C :=
    hCap g e _ (sourceQuestion_frame_length (select b) (hSelect b))
  have hA := nativePlacedSourceAdversary_size_le first prep core sink K C (body w) answer p q hp hq
  let T := nativePublicSourceBase first prep core sink
  let bound := 2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
    numInstr (body w)+first.outW.length+numInstr (responseAny T.first K C)+1
  have hReal : ((T.publicCpaProver K C (publicReplyContinuation (first.outW.map core) (body w)) answer
      (true :: p.fixedCode (Question.frameWidth 9) ++ q.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ bound := by
    exact_mod_cast hA
  exact nativePublicSourceBranchValue_hiding S κ L K C first prep core sink (body w) answer select hSelect σ η hFits
    (hReal.trans (hSize w)) hSecure (hProtected w)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceAttemptPathLogs


set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval NativeMeasurement

/-- Parse the source's grouped record list into the exact verifier log. -/
def nativeSourceGroupedLog (K : ℕ) (request : ℕ → RSPAttemptRequest) (records : List NativeSourcePublicRecord) : RSPAttemptLog :=
  nativeSourceWindowPrefixLog K request (fun i => records.getD i ([],[],fun _ => false)) records.length

private theorem cvqcPrivate14_windowLog_congr_prefix (K N : ℕ) (req : ℕ → RSPAttemptRequest)
    (f g : ℕ → NativeSourcePublicRecord) (h : ∀ i < N, f i = g i) :
    nativeSourceWindowPrefixLog K req f N = nativeSourceWindowPrefixLog K req g N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [nativeSourceWindowPrefixLog,nativeSourceWindowPrefixLog,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem cvqcPrivate14_indexedLog_congr_prefix {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (coins other : ℕ → RSPAttemptCoins S κ L bits)
    (f g : ℕ → Str × Str) (hCoins : ∀ i < N, coins i = other i) (hRaw : ∀ i < N, f i = g i) :
    rspIndexedLog decode C₀ d modes coins f N = rspIndexedLog decode C₀ d modes other g N := by
  induction N with
  | zero => simp [rspIndexedLog,rspKeptIndices]
  | succ n ih =>
    rw [rspIndexedLog_succ,rspIndexedLog_succ,ih (fun i hi => hCoins i (by omega)) (fun i hi => hRaw i (by omega)),
      hCoins n (by omega),hRaw n (by omega)]

private theorem cvqcPrivate14_completedReplies_flatMap {A : Type*} (indices : List A) (raw : A → Str × Str) (cap : ℕ) :
    rspCompletedReplies (indices.flatMap (fun i => [(raw i).1.take cap,(raw i).2.take cap])) =
      indices.map (fun i => ((raw i).1.take cap,(raw i).2.take cap)) := by
  induction indices with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append,rspCompletedReplies,ih]

/-- The original two raw reply fibers remain in the verifier path after
any outer clipping. The measured path uses the entire reply words. -/
theorem nativeSourceRawArray_replies (P : Prover) (msg : ℕ → Str) (N cap : ℕ)
    (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val) (i : Fin N) :
    let tr := attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)
    (rspCompletedReplies (tr.map fun row => row.2.take cap)).getD i.val ([],[]) =
      ((nativeSourceRawArray P out i.val).1.take cap,(nativeSourceRawArray P out i.val).2.take cap) := by
  intro tr
  let raw (j : Fin N) := nativeSourceRawArray P out j.val
  have h (j : Fin N) : raw j = (reply P.steps[2*j.val]? (out j).1, reply P.steps[2*j.val+1]? (out j).2) := by
    simp [raw,nativeSourceRawArray]
  rw [show tr = _ from attemptPathTranscript_eq_initialArray P msg N out]
  simp only [List.map_flatMap,List.map_cons,List.map_nil]
  have hFlat : (List.finRange N).flatMap (fun j =>
      [(reply P.steps[2*j.val]? (out j).1).take cap,(reply P.steps[2*j.val+1]? (out j).2).take cap]) =
      (List.finRange N).flatMap (fun j => [(raw j).1.take cap,(raw j).2.take cap]) := by
    apply List.flatMap_congr
    intro j _
    rw [h]
  rw [hFlat,cvqcPrivate14_completedReplies_flatMap (List.finRange N) raw cap]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_finRange]
  rfl

/-- The chronological record list computes exactly its indexed source
log, including the verdict and retained labels. -/
theorem nativeSourceGroupedLog_eq_indexed {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) :
    let req := rspIndexedRequest C₀ d modes coins
    let indexed := nativeSourceIndexedRecord decode C₀ d modes coins raw
    let records := (List.finRange N).map (fun i => indexed i.val)
    nativeSourceGroupedLog modes.length req records = rspIndexedLog decode C₀ d modes coins raw N := by
  intro req indexed records
  have hRecords : records.length = N := by simp [records]
  have hAt (i : ℕ) (hi : i < N) : records.getD i ([],[],fun _ => false) = indexed i := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [records,List.getElem_map,List.getElem_finRange]
    rfl
  unfold nativeSourceGroupedLog
  rw [hRecords,cvqcPrivate14_windowLog_congr_prefix modes.length N req _ indexed hAt]
  exact nativeSourceWindowPrefixLog_indexed decode C₀ d modes coins raw N

/-- The actual clipped trajectory replay uses the same indexed coin and
raw reply arrays as the exact split physical source experiment. -/
theorem rspVerifierPrefixLog_eq_sourceSections {S : QFHEScheme} {κ L bits N : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d cap : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val) (suffix : Str) (msg : ℕ → Str) :
    let tape := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (setup,cipher)) ++ suffix
    let coins := rspSourceSectionCoins setup cipher
    let tr := attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)
    let raw := nativeSourceRawArray P out
    rspIndexedLog decode C₀ d modes coins (fun i => ((raw i).1.take cap,(raw i).2.take cap)) N =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (tr.map fun row => row.2.take cap) := by
  intro tape coins tr raw
  have hTr : tr.length = 2*N := by
    change (attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)).length = _
    rw [attemptPathTranscript_eq_initialArray]
    simp [List.length_flatMap,List.sum_replicate,mul_comm]
  rw [rspVerifierPrefixLog_eq_indexed]
  simp only [List.length_map,hTr,show 2*N/2 = N by omega]
  exact cvqcPrivate14_indexedLog_congr_prefix decode C₀ d N modes coins (fun i => rspAttemptCoinsAt S κ L bits i tape)
    (fun i => ((raw i).1.take cap,(raw i).2.take cap))
    (fun i => (rspCompletedReplies (tr.map fun row => row.2.take cap)).getD i ([],[]))
    (fun i hi => (rspSourceSectionCoins_parse setup cipher suffix ⟨i,hi⟩).symm)
    (fun i hi => (nativeSourceRawArray_replies P msg N cap out ⟨i,hi⟩).symm)

/-- Exact original verifier log from the native recorded source path.
The chart stores full original raw words but the verifier reads the
same fields under its actual message cap. -/
theorem nativeSourceGroupedLog_eq_literal {S : QFHEScheme} {κ L bits N packetSize data gates reports cap : ℕ}
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val) (suffix : Str) (msg : ℕ → Str)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCap : reports ≤ cap) (hNine : 9 ≤ cap) :
    let tape := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (setup,cipher)) ++ suffix
    let coins := rspSourceSectionCoins setup cipher
    let req := rspIndexedRequest C₀ d modes coins
    let decode := sourceFirstDecoder sourceCircuit.code
    let records := (List.finRange N).map (fun i => nativeSourceIndexedRecord decode C₀ d modes coins (nativeSourceRawArray P out) i.val)
    let tr := attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)
    nativeSourceGroupedLog modes.length req records =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (tr.map fun row => row.2.take cap) := by
  intro tape coins req decode records tr
  let raw := nativeSourceRawArray P out
  let clipped i := ((raw i).1.take cap,(raw i).2.take cap)
  have hLeft : nativeSourceGroupedLog modes.length req records = rspIndexedLog decode C₀ d modes coins raw N :=
    nativeSourceGroupedLog_eq_indexed decode C₀ d N modes coins raw
  have hFit (i : ℕ) := rspIndexedRequest_report_fit hPackets hCap hNine C₀ d modes coins i
  have hClip : rspIndexedLog decode C₀ d modes coins clipped N = rspIndexedLog decode C₀ d modes coins raw N :=
    rspIndexedLog_clip sourceCircuit.code C₀ d cap N modes coins raw (fun i _ => (hFit i).1) (fun i _ => (hFit i).2)
  exact hLeft.trans (hClip.symm.trans (rspVerifierPrefixLog_eq_sourceSections P decode C₀ d cap modes setup cipher out suffix msg))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceComplexTimeline


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

section ComplexChronology

variable (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] [∀ i, Module ℂ (V i)]

/-- Carry complex phase coefficients through the same chronological
live register widths. The final real trace is taken after composition. -/
noncomputable def sourceComplexChronologicalApply (initial : V 0) :
    (k : ℕ) → MultilinearMap ℂ (fun i : Fin k => V i.val →ₗ[ℂ] V (i.val+1)) (V k)
  | 0 => MultilinearMap.constOfIsEmpty ℂ _ initial
  | k+1 => (LinearMap.applyₗ.compMultilinearMap (sourceComplexChronologicalApply initial k)).uncurryRight

omit [∀ i, Module ℝ (V i)] in
private theorem cvqcPrivate15_sourceComplexChronologicalApply_succ (initial : V 0) (k : ℕ)
    (K : ∀ i : Fin (k+1), V i.val →ₗ[ℂ] V (i.val+1)) :
    sourceComplexChronologicalApply V initial (k+1) K =
      K (Fin.last k) (sourceComplexChronologicalApply V initial k (fun i => K i.castSucc)) := rfl

/-- Using complex-linear maps leaves every originally defined native
source operator evaluation unchanged. -/
theorem sourceComplexChronologicalApply_eq_real (initial : V 0) (k : ℕ)
    (K : ∀ i : Fin k, V i.val →ₗ[ℂ] V (i.val+1)) (L : ∀ i : Fin k, V i.val →ₗ[ℝ] V (i.val+1))
    (h : ∀ i, ∀ x, K i x = L i x) :
    sourceComplexChronologicalApply V initial k K = dependentChronologicalApply V initial k L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cvqcPrivate15_sourceComplexChronologicalApply_succ,dependentChronologicalApply_succ,ih _ _ (fun i => h i.castSucc)]
    exact h (Fin.last k) _

end ComplexChronology

private noncomputable def cvqcPrivate15_complexAttemptWindow {V : Type*} [AddCommGroup V] [Module ℂ V]
    (step : ℕ → V →ₗ[ℂ] V) (window : List ℕ) : V →ₗ[ℂ] V :=
  window.foldr (fun i rest => rest.comp (step i)) LinearMap.id

private theorem cvqcPrivate15_complexAttemptWindow_eq_real {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    (step : ℕ → V →ₗ[ℂ] V) (realStep : ℕ → V →ₗ[ℝ] V) (window : List ℕ)
    (h : ∀ i, ∀ x, step i x = realStep i x) (x : V) :
    cvqcPrivate15_complexAttemptWindow step window x = nativeAttemptWindow realStep window x := by
  induction window generalizing x with
  | nil => rfl
  | cons i window ih =>
    change cvqcPrivate15_complexAttemptWindow step window (step i x) = nativeAttemptWindow realStep window (realStep i x)
    rw [h i x,ih]

private def cvqcPrivate15_composeSourceWindow {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    (before : A →ₗ[ℂ] A) (after : B →ₗ[ℂ] B) : (A →ₗ[ℂ] B) →ₗ[ℂ] (A →ₗ[ℂ] B) where
  toFun T := (after.comp T).comp before
  map_add' T K := by ext x; simp
  map_smul' c T := by ext x; simp

/-- The complex chronological map runs each fixed test and surplus call,
retained map, and original second response at exactly the original step. -/
noncomputable def nativeSourceOriginalWindowsComplex (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows) (anchor : ℕ → Fin 9)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) :
    MultilinearMap ℂ (fun i : Fin windows.before.length => NativeSourcePublicState P.n i.val →ₗ[ℂ]
      NativeSourcePublicState P.n (i.val+1)) (NativeSourcePublicState P.n windows.before.length) :=
  let fixed k i := nativeUnretainedPublicTransformComplex k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let after k := nativeRetainedSecondTransformComplex k (nativeOriginalRetainedStep P windows true k) (anchor k)
  (cvqcPrivate15_complexAttemptWindow (fixed windows.before.length) windows.after).compMultilinearMap
    ((sourceComplexChronologicalApply (NativeSourcePublicState P.n) (Finsupp.single [] ρ) windows.before.length).compLinearMap
      (fun i => cvqcPrivate15_composeSourceWindow (cvqcPrivate15_complexAttemptWindow (fixed i.val) (windows.before.get i).1) (after i.val)))

set_option maxHeartbeats 6400000 in
theorem nativeSourceOriginalWindowsComplex_eq_real (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows) (anchor : ℕ → Fin 9)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (T : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℂ] NativeSourcePublicState P.n (i.val+1)) :
    nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request T =
      nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (fun i => (T i).restrictScalars ℝ) := by
  let V := NativeSourcePublicState P.n
  let N := windows.before.length
  let start : V 0 := Finsupp.single [] ρ
  let fixed k i := nativeUnretainedPublicTransformComplex k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let fixedR k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let second k := nativeRetainedSecondTransformComplex k (nativeOriginalRetainedStep P windows true k) (anchor k)
  let secondR k := nativeRetainedSecondTransform k (nativeOriginalRetainedStep P windows true k) (anchor k)
  let cs (i : Fin N) := ((second i.val).comp (T i)).comp (cvqcPrivate15_complexAttemptWindow (fixed i.val) (windows.before.get i).1)
  let rs (i : Fin N) := ((secondR i.val).comp ((T i).restrictScalars ℝ)).comp (nativeAttemptWindow (fixedR i.val) (windows.before.get i).1)
  let B := cvqcPrivate15_complexAttemptWindow (fixed N) windows.after
  let BR := nativeAttemptWindow (fixedR N) windows.after
  have hFixed (k i : ℕ) (x : V k) : fixed k i x = fixedR k i x := rfl
  have hStep (i : Fin N) (x : V i.val) : cs i x = rs i x := by
    have hWindow := cvqcPrivate15_complexAttemptWindow_eq_real (fixed i.val) (fixedR i.val) (windows.before.get i).1 (hFixed i.val) x
    change second i.val (T i (cvqcPrivate15_complexAttemptWindow (fixed i.val) (windows.before.get i).1 x)) =
      second i.val (T i (nativeAttemptWindow (fixedR i.val) (windows.before.get i).1 x))
    exact congrArg (fun y => second i.val (T i y)) hWindow
  have hCore := sourceComplexChronologicalApply_eq_real V start N cs rs hStep
  have hLhs : nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request T = B (sourceComplexChronologicalApply V start N cs) := by
    simp only [nativeSourceOriginalWindowsComplex,LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply,
      cvqcPrivate15_composeSourceWindow,LinearMap.coe_mk,AddHom.coe_mk,B,cs,V,N,start,fixed,second]
  have hRhs : nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (fun i => (T i).restrictScalars ℝ) =
      BR (dependentChronologicalApply V start N rs) :=
    nativeSourceOriginalWindows_apply P S κ L ρ windows anchor decode request (fun i => (T i).restrictScalars ℝ)
  calc
    _ = B (sourceComplexChronologicalApply V start N cs) := hLhs
    _ = B (dependentChronologicalApply V start N rs) := congrArg B hCore
    _ = BR (dependentChronologicalApply V start N rs) := cvqcPrivate15_complexAttemptWindow_eq_real (fixed N) (fixedR N) windows.after (hFixed N) _
    _ = _ := hRhs.symm

/-- Evaluate the original history-dependent effect in complex form,
tracing away all auxiliary registers from the ordered live core. -/
noncomputable def nativeSourceHistoryObservableComplex (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ) : NativeSourcePublicState n k →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun history =>
    { toFun := fun ρ => (effect history * referenceMarginal (nativeSourceLiveCore n k) ρ).trace
      map_add' := by
        intro a b
        have h : referenceMarginal (nativeSourceLiveCore n k) (a+b) = referenceMarginal (nativeSourceLiveCore n k) a +
            referenceMarginal (nativeSourceLiveCore n k) b := by
          ext u v
          simp only [referenceMarginal,Matrix.of_apply,Matrix.add_apply,Finset.sum_add_distrib]
        rw [h,Matrix.mul_add,Matrix.trace_add]
      map_smul' := by
        intro z a
        have h : referenceMarginal (nativeSourceLiveCore n k) (z • a) = z • referenceMarginal (nativeSourceLiveCore n k) a := by
          ext u v
          simp only [referenceMarginal,Matrix.of_apply,Matrix.smul_apply,Finset.smul_sum]
        simp only [h,Matrix.mul_smul,Matrix.trace_smul,RingHom.id_apply] }

theorem nativeSourceHistoryObservableComplex_re (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ) (x : NativeSourcePublicState n k) :
    (nativeSourceHistoryObservableComplex n k effect x).re = nativeSourceHistoryObservable n k effect x := by
  simp only [nativeSourceHistoryObservableComplex,nativeSourceHistoryObservable,Finsupp.lsum_apply,Finsupp.sum,
    Complex.re_sum,LinearMap.coe_mk,AddHom.coe_mk]

/-- The selected original source comparison can use local phase
circuits at each other signed site. All intervening ordinary source
calls, raw record groups, and the final original observable are fixed. -/
theorem nativeSourceOriginalWindows_localPhases_re_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (U : Finset (Fin windows.before.length)) (family : Fin windows.before.length → SourceDefectFamily)
    (outside : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℂ] NativeSourcePublicState P.n (i.val+1))
    (η : ℝ) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let F := (nativeSourceHistoryObservableComplex P.n windows.before.length effect).compMultilinearMap
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request)
    let experiment (z : ↥U → Fin 4) := F (fun i => if hi : i ∈ U then
      nativeSourcePolarizedTransformComplex S κ L first next choose i.val (family i) (z ⟨i,hi⟩) else outside i)
    (∀ z : ↥U → Fin 4, experiment z = ((experiment z).re : ℂ)) →
    (∀ z : ↥U → Fin 4, |(experiment z).re| ≤ η) →
    |nativeSourceHistoryObservable P.n windows.before.length effect
      (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (fun i => if i ∈ U then
        nativeSourceFamilyTransform S κ L first next choose i.val (family i) else (outside i).restrictScalars ℝ))| ≤
      (4 : ℝ)^U.card*η := by
  intro first next F experiment hReal hBound
  let phase (i : Fin windows.before.length) (z : Fin 4) := nativeSourcePolarizedTransformComplex S κ L first next choose i.val (family i) z
  let K (i : Fin windows.before.length) := if i ∈ U then nativeSourceFamilyTransformComplex S κ L first next choose i.val (family i) else outside i
  have hLocal := sourceSelected_localPhases_abs_le F U outside phase η hReal hBound
  have hPhase : (fun i => if i ∈ U then ∑ z : Fin 4, zPhase z • phase i z else outside i) = K := by
    funext i
    unfold K
    by_cases hi : i ∈ U
    · simp only [if_pos hi,phase]
      exact (nativeSourceFamilyTransform_localPhases (n := P.n) S κ L first next choose i.val (family i)).symm
    · simp only [if_neg hi]
  rw [hPhase] at hLocal
  have hK : (fun i => (K i).restrictScalars ℝ) = fun i => if i ∈ U then
      nativeSourceFamilyTransform S κ L first next choose i.val (family i) else (outside i).restrictScalars ℝ := by
    funext i
    by_cases hi : i ∈ U
    · rw [if_pos hi,show K i = nativeSourceFamilyTransformComplex S κ L first next choose i.val (family i) from if_pos hi]
      rfl
    · rw [if_neg hi,show K i = outside i from if_neg hi]
  have hEffect := nativeSourceOriginalWindowsComplex_eq_real P S κ L ρ windows anchor decode request K
  rw [hK] at hEffect
  change |(nativeSourceHistoryObservableComplex P.n windows.before.length effect
    (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request K)).re| ≤ _ at hLocal
  rw [nativeSourceHistoryObservableComplex_re,hEffect] at hLocal
  exact hLocal

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeLocalAttempt


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript HonestSourceEval
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem cvqcPrivate16_nativeSourceAttempt_onRegister_refl {n : ℕ} (ψ : QState n) :
    Steane.onRegister (Function.Embedding.refl (Fin n)) ψ = ψ := by
  funext x
  have h : Steane.outsideZero (Function.Embedding.refl (Fin n)) x := fun j hj => (hj ⟨j,rfl⟩).elim
  rw [Steane.onRegister,if_pos h]
  rfl

/-- The original pair of replies in an unretained call stays on the
current live chart regardless of the recorded test result. -/
noncomputable def nativeSourceFixedAttemptKet {n : ℕ} (first next : RoundStep n) (msg second : Str)
    (raw : Qubits first.outW.length × Qubits next.outW.length) (ψ : QState n) : QState n :=
  response (some next) second (response (some first) msg ψ raw.1) raw.2

/-- Install an original two-reply attempt in the ordered circuit. The
record may include the bounded original formatter's actual output. -/
noncomputable def nativeSourceFixedAttemptLocalCall {n tape : ℕ} (first next : RoundStep n) (msg second : Str)
    (C : Layered (n+tape)) (a : Qubits tape)
    (record : Qubits first.outW.length × Qubits next.outW.length → Qubits tape)
    (hRecord : Function.Injective record)
    (hRun : ∀ ψ : QState n, runLayered C (withPacket ψ a) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        withPacket (nativeSourceFixedAttemptKet first next msg second (u,v) ψ) (record (u,v))) :
    NativeSourceLocalCall n n tape where
  Report := Qubits first.outW.length × Qubits next.outW.length
  finiteReport := inferInstance
  input := Function.Embedding.refl _
  circuit := C
  seed := a
  guard := fun _ => true
  record := record
  ket := nativeSourceFixedAttemptKet first next msg second
  distinct := hRecord
  replay ψ := by
    change runLayered C (withPacket (Steane.onRegister (Function.Embedding.refl (Fin n)) ψ) a) = _
    rw [cvqcPrivate16_nativeSourceAttempt_onRegister_refl,hRun,Fintype.sum_prod_type]

/-- When no source label is kept, the actual original response pair
can be fed directly to the ordered tape without any extra generator.
In particular this is the surplus preparation after all keeps. -/
noncomputable def nativeSourceFixedUnformattedCall {S : QFHEScheme} {κ L bits : ℕ} (P : Prover)
    (k i : ℕ) (A : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits) (work : ℕ) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    NativeSourceLocalCall (nativeSourceWidth P.n k) (nativeSourceWidth P.n k)
      (nativeSourceAttemptTapeWidth first.outW.length next.outW.length work) := by
  intro first next
  let n := nativeSourceWidth P.n k
  let r := first.outW.length
  let s := next.outW.length
  let widths := nativeSourceAttemptSlices r s work
  let F := nativeSourceAttemptFirstRaw r s work
  let B := nativeSourceAttemptSecondRaw r s work
  let a := nativeSourceAttemptSeed r s work
  let C := nativeSourceFixedAttempt P k i A coins F B
  let record (p : Qubits r × Qubits s) := nativeSourceAttemptRawPair work p.1 p.2
  have hInjective : Function.Injective record := by
    intro u v h
    exact Prod.ext ((nativeSourceAttemptRawPair_first work u.1 u.2).symm.trans
      ((congrArg (fun b => b ∘ F) h).trans (nativeSourceAttemptRawPair_first work v.1 v.2)))
      ((nativeSourceAttemptRawPair_second work u.1 u.2).symm.trans
        ((congrArg (fun b => b ∘ B) h).trans (nativeSourceAttemptRawPair_second work v.1 v.2)))
  refine nativeSourceFixedAttemptLocalCall first next (rspAttemptFirstPacket A coins) A.secondMessage C a record hInjective ?_
  intro ψ
  have hRun := nativeSourceFixedAttempt_run P k i A coins F B a
    (nativeSourceAttemptSeed_blank r s work 0 (by decide)) (nativeSourceAttemptSeed_blank r s work 1 (by decide))
    (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 0)) ψ
  exact hRun

/-- The actual native source test fits into the stationary chart and
keeps both original replies and the verifier's decoded vote. -/
theorem nativeSourceFixedTestLocalCall {S : QFHEScheme} {κ level bits cap t : ℕ}
    {f : Str → Str} (P : Prover) (k i : ℕ) (coins : RSPAttemptCoins S κ level bits) (code : Str)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hf : ∀ {q : ℕ} (u v : Template q) (z : Qubits q),
      let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.test trial) coins
      f (instantiate z (nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v)) =
        [trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate z u)) (instantiate z v)]) :
    let n := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
    let request := RSPAttemptRequest.test trial
    let w := nativeSourceCanonicalVoteTemplate r s coins code
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    let width := nativeSourceAttemptTapeWidth r s work
    let C := nativeSourceFixedAttempt P k i request coins F B ++ Steane.embedCircuit (packetWire n width) (programCircuit M cap t L w)
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap → ∀ hFit : 1 ≤ cap,
      ∃ T : NativeSourceLocalCall n n width, ∃ report : (Qubits r × Qubits s) ≃ T.Report,
        T.circuit = C ∧ T.seed = a ∧ T.input = Function.Embedding.refl _ ∧ (∀ b, T.guard b = true) ∧
        (∀ u v, T.record (report (u,v)) ∘ F = u ∧ T.record (report (u,v)) ∘ B = v ∧
          T.record (report (u,v)) (markedProgramRecordPorts M L hFit 0) = trial.acceptsReport
            (rspAttemptDecode (sourceFirstDecoder code) request coins (List.ofFn u)) (List.ofFn v)) ∧
        (∀ u v j, T.record (report (u,v)) (nativeSourceAttemptAnswer r s work j) = false) ∧
        ∀ u v ψ, T.ket (report (u,v)) ψ = nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket request coins)
          request.secondMessage (u,v) ψ := by
  intro n first next r s trial request w work L F B a width C hTime hCap hFit
  obtain ⟨row,hRead,hBlank,hRun⟩ := nativeSourceTapeCanonicalVote_run P k i coins code M hf hTime hCap hFit
  let record (p : Qubits r × Qubits s) := row p.1 p.2
  have hInjective : Function.Injective record := by
    intro u v h
    exact Prod.ext (((hRead u.1 u.2).1).symm.trans ((congrArg (fun b => b ∘ F) h).trans (hRead v.1 v.2).1))
      (((hRead u.1 u.2).2.1).symm.trans ((congrArg (fun b => b ∘ B) h).trans (hRead v.1 v.2).2.1))
  let T := nativeSourceFixedAttemptLocalCall first next (rspAttemptFirstPacket request coins) request.secondMessage
    C a record hInjective hRun
  exact ⟨T,Equiv.refl _,rfl,rfl,rfl,fun _ => rfl,hRead,hBlank,fun _ _ _ => rfl⟩

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapePhaseContinuation


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- A continuation on the old chart can use the protected tape and
leave the two appended phase guard wires for the final readout. -/
theorem nativeSourcePhaseGuard_embed_commute {m : ℕ} (W : Layered m) (χ : QState (m+2)) :
    markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
      (runLayered (Steane.embedCircuit (coreWire m 2) W) χ) =
    runLayered (Steane.embedCircuit (coreWire m 2) W)
      (markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits χ) := by
  apply runLayered_historyFiber
  intro l hl g hg j hj x b
  obtain ⟨core,rfl⟩ := NativeTapeTemplate.embedded_target_mem (coreWire m 2) W hl hg hj
  funext i
  apply Function.update_of_ne
  intro he
  have hv := congrArg Fin.val he
  change m+i.val = core.val at hv
  omega

/-- The reconstructed label and the original reserved second reply
can be recorded before checking the phase guards. On the successful
guard fiber this is the exact raw branch with its original weight. -/
theorem nativeSourcePhaseGuard_reconstructedSecond {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (answer : Fin 9 ↪ Fin tape) (dst : Fin (reentryResponseStep B anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (ψ : QState (regularTagWidth n)) (χ : QState (regularTagWidth n+tape+2)) (c : ℂ)
    (hAnswer : ∀ j, a (answer j) = false) (hDst : ∀ j, a (dst j) = false)
    (hApart : ∀ j, dst j ∉ Set.range answer) :
    let m := regularTagWidth n+tape
    let W := (nativeSourceTapeReentryLayout n tape answer).moveLabel ++
      nativeSourceFixedReply (reentryResponseStep B anchor []) [] dst
    (∀ x : Qubits (m+2), (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape ≠ a → χ x = 0) →
    (∀ x : Qubits (m+2), (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape = a →
      x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
      c * χ x = ψ ((x ∘ coreWire m 2) ∘ coreWire (regularTagWidth n) tape)) →
    c • markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
      (runLayered (Steane.embedCircuit (coreWire m 2) W) χ) =
      ∑ v : Qubits 9, ∑ raw : Qubits B.outW.length,
        let φ := nativeMarkedSecondLinear B anchor [] raw (retainedRecordedKet v ψ ∘ retainedLayoutBasis n)
        let b := Steane.replaceBits dst (Steane.replaceBits answer a v) (reentryResponseReport B anchor [] raw)
        withPacket (n := m) (packet := 2) (withPacket φ b) nativeSourceAcceptedPhaseBits := by
  intro m W hSupport hAmplitude
  rw [nativeSourcePhaseGuard_embed_commute,← Steane.runLayered_smul,
    nativeSourcePhaseGuard_project a ψ χ c hSupport hAmplitude,withPacket_embed]
  rw [show runLayered W (withPacket ψ a) = _ from
    nativeSourceTapeReconstructedSecond_run B anchor [] answer dst a hAnswer hDst hApart ψ]
  funext x
  simp only [withPacket,Finset.sum_apply]
  split <;> simp_all

/-- The old-label phase keeps the decoder's protected label and
takes the original second response on the already recorded live chart. -/
theorem nativeSourcePhaseGuard_savedSecond {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (dst : Fin (reentryResponseStep B anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (ψ : QState (regularTagWidth n)) (χ : QState (regularTagWidth n+tape+2)) (c : ℂ)
    (hDst : ∀ j, a (dst j) = false) :
    let m := regularTagWidth n+tape
    let W := nativeSourceFixedReply (reentryResponseStep B anchor []) [] dst
    (∀ x : Qubits (m+2), (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape ≠ a → χ x = 0) →
    (∀ x : Qubits (m+2), (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape = a →
      x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
      c * χ x = ψ ((x ∘ coreWire m 2) ∘ coreWire (regularTagWidth n) tape)) →
    c • markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
      (runLayered (Steane.embedCircuit (coreWire m 2) W) χ) =
      ∑ raw : Qubits B.outW.length,
        let φ := nativeMarkedSecondLinear B anchor [] raw ψ
        let b := Steane.replaceBits dst a (reentryResponseReport B anchor [] raw)
        withPacket (n := m) (packet := 2) (withPacket φ b) nativeSourceAcceptedPhaseBits := by
  intro m W hSupport hAmplitude
  rw [nativeSourcePhaseGuard_embed_commute,← Steane.runLayered_smul,
    nativeSourcePhaseGuard_project a ψ χ c hSupport hAmplitude,withPacket_embed]
  rw [show runLayered W (withPacket ψ a) = _ from
    nativeSourceTapeReenteredSecond_run B anchor [] dst a hDst ψ]
  funext x
  simp only [withPacket,Finset.sum_apply]
  split <;> simp_all

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapePhaseReply


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Run the first original response at its unchanged live coordinates,
copy all raw outcomes to the protected row, then execute the common
phase circuit on the enlarged chart with freshly allocated guards. -/
def nativeSourceTapeFirstPhase {n tape : ℕ} (first : RoundStep n)
    (message : Str) (raw : Fin first.outW.length ↪ Fin tape)
    (phase : Layered (regularTagWidth n+tape+2)) : Layered (regularTagWidth n+tape+2) :=
  Steane.embedCircuit (coreWire (regularTagWidth n+tape) 2)
    (Steane.embedCircuit (sourceTapeChartPlacement (regularTagInputWire n) tape)
      (nativeSourceFixedReply first message raw)) ++ phase

/-- There is one chronological phase circuit for all original raw first
replies. Its coherent state equals the sum of the physically recorded
source branches with both phase guard cells initially blank. -/
theorem nativeSourceTapeFirstPhase_run {n tape : ℕ} (first : RoundStep n)
    (message : Str) (dst : Fin first.outW.length ↪ Fin tape)
    (phase : Layered (regularTagWidth n+tape+2)) (a : Qubits tape) (ψ : QState n)
    (hBlank : ∀ j, a (dst j) = false) :
    let m := regularTagWidth n+tape
    let initial := withPacket (Steane.onRegister (regularTagInputWire n) ψ) a
    runLayered (nativeSourceTapeFirstPhase first message dst phase)
      (withPacket (n := m) (packet := 2) initial (fun _ => false)) =
      ∑ raw : Qubits first.outW.length,
        let data := Steane.onRegister (regularTagInputWire n) (response (some first) message ψ raw)
        let record := Steane.replaceBits dst a raw
        runLayered phase (withPacket (n := m) (packet := 2) (withPacket data record) (fun _ => false)) := by
  intro m initial
  let W := nativeSourceFixedReply first message dst
  let e := sourceTapeChartPlacement (regularTagInputWire n) tape
  let V := Steane.embedCircuit (coreWire m 2) (Steane.embedCircuit e W)
  let φ (raw : Qubits first.outW.length) : QState (n+tape) :=
    withPacket (response (some first) message ψ raw) (Steane.replaceBits dst a raw)
  let out (σ : QState (n+tape)) :=
    withPacket (n := m) (packet := 2) (Steane.onRegister e σ) (fun _ => false)
  have hIn : withPacket (n := m) (packet := 2) initial (fun _ => false) = out (withPacket ψ a) := by
    unfold initial out
    rw [sourceTapeChartPlacement_withPacket]
  have hOut (raw : Qubits first.outW.length) :
      out (φ raw) = withPacket (n := m) (packet := 2)
        (withPacket (Steane.onRegister (regularTagInputWire n) (response (some first) message ψ raw))
          (Steane.replaceBits dst a raw)) (fun _ => false) := by
    unfold out φ
    rw [sourceTapeChartPlacement_withPacket]
  have hRun (σ : QState (n+tape)) : runLayered V (out σ) = out (runLayered W σ) := by
    unfold V out
    rw [withPacket_embed,Steane.run_onRegister]
  have hSum : out (∑ raw, φ raw) = ∑ raw, out (φ raw) := by
    funext x
    simp only [out,withPacket,Steane.onRegister,Finset.sum_apply]
    split
    · split <;> simp
    · simp
  change runLayered (V++phase) (withPacket (n := m) (packet := 2) initial (fun _ => false)) = _
  rw [hIn,show runLayered (V++phase) (out (withPacket ψ a)) =
      runLayered phase (runLayered V (out (withPacket ψ a))) from List.foldl_append ..,hRun]
  rw [show runLayered W (withPacket ψ a) = ∑ raw, φ raw from nativeSourceFixedReply_run first message dst a hBlank ψ,hSum]
  rw [← nativeCircuitLinear_apply,map_sum]
  simp only [nativeCircuitLinear_apply,hOut]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeSubexponential


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- The selected comparison has polynomial overhead on the full live
chart. The cost uses the original input and output multiplicities,
the protected tape width, and the supplied chronological gate count. -/
theorem nativePlacedSourceBudget_polynomial : ∃ p : Polynomial ℕ,
    ∀ {n m : ℕ} (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m)
      (sink : Fin m) (K C gates M : ℕ),
      m+first.inW.length+first.outW.length+numInstr first.circ+numInstr prep+gates ≤ M →
      K ≤ M → C ≤ M →
      let T := nativePublicSourceBase first prep core sink
      2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+gates+
        first.outW.length+numInstr (responseAny T.first K C)+1 ≤ p.eval M := by
  let X : Polynomial ℕ := Polynomial.X
  let response := (X+1)*(X+1)*(X*1902058)+X*(3+35*(126*(X+1)+92))+X
  let p := 2*(12*X+10)+2*(X+X)+Polynomial.C (3*(1+2*Question.frameWidth 9))+X+X+X+response+1
  refine ⟨p,?_⟩
  intro n m first prep core sink K C gates M hInput hK hC T
  have hIn : first.inW.length ≤ M := by omega
  have hOut : first.outW.length ≤ M := by omega
  have hFirst : numInstr first.circ ≤ M := by omega
  have hPrep : numInstr prep ≤ M := by omega
  have hGates : gates ≤ M := by omega
  have hLength : T.first.inW.length = first.inW.length := by
    change ((first.inW.map core).map _).length = _
    simp only [List.length_map]
  have hWidth : T.dataSize K C ≤ 12*M+10 := by
    change m+(first.outW.map core).length+NativePacket.width K C T.first.inW.length ≤ _
    rw [List.length_map,hLength]
    simp only [NativePacket.width,NativePacket.inputs,NativeProgramInterpreter.width]
    omega
  have hCirc : numInstr T.first.circ = numInstr first.circ :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hLoader : responseLoadCost T.first.inW ≤ M*(3+35*(126*(M+1)+92)) := by
    refine (responseLoadCost_le T.first.inW).trans ?_
    rw [hLength]
    gcongr
  have hResp : numInstr (responseAny T.first K C) ≤ (M+1)*(M+1)*(M*1902058)+M*(3+35*(126*(M+1)+92))+M := by
    have h := responseAny_numInstr_le T.first K C
    dsimp only at h
    have hTin := hLength.le.trans hIn
    have hTc := hCirc.le.trans hFirst
    exact h.trans (by gcongr)
  simp only [p,X,response,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  gcongr

/-- At the paper's stopped cutoff the same security exponent absorbs
both the complete physical challenge overhead and the phase expansion
loss. The continuation can occupy any supplied full-chart placement. -/
theorem nativePlacedSourceSecurity_of_power {S : QFHEScheme} (hS : S.Efficient)
    {b : ℕ} {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ)
    (hSecurity : ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget*(μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      Real.exp (loss*(μ : ℝ)^2)*η μ ≤ Real.exp (-(μ : ℝ))) :
    ∃ key cipher : Polynomial ℕ,
      (∀ κ L (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
        q.length = Question.frameWidth 9 →
        let keys := S.gen κ L (List.ofFn g)
        keys.2.length ≤ key.eval (κ+L) ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ cipher.eval (κ+L)) ∧
      ∀ (gridScale timeScale : ℝ), 0 ≤ timeScale → ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
        (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (gridScale*μ) →
          sourceCpaSwitchCoefficient K (8*μ)*(4 : ℝ)^(8*μ)*η μ ≤ Real.exp (-(μ : ℝ))) ∧
        ∀ {n m : ℕ} (L M : ℕ) (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
          (axes : SourceAxisRequest) (reference : Question 9) (_hRef : reference.jointSize ≤ 3),
          let K := key.eval (μ^b+L)
          let C := cipher.eval (μ^b+L)
          let T := nativePublicSourceBase first prep core sink
          ∀ (body : PublicSourceResidualWord → Layered (T.dataSize K C)) (answer : Fin (T.dataSize K C)),
          μ^b+L ≤ M → (M : ℝ) ≤ Real.exp (timeScale*(μ : ℝ)^2) →
          (∀ w, m+first.inW.length+first.outW.length+numInstr first.circ+numInstr prep+numInstr (body w) ≤ M) →
          (∀ word l, l ∈ body word → ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
            ∀ r : Fin (first.outW.map core).length,
              coreWire (m+(first.outW.map core).length) (T.packetSize K C)
                (packetWire m (first.outW.map core).length r) ≠ j) →
          |publicSourceResidualScore (nativePlacedSourceWordValue S (μ^b) L K C first prep core sink body answer)
            axes reference| ≤ 20*η μ := by
  obtain ⟨key,cipher,hCap⟩ := sourcePacketLengths_polynomial hS
  obtain ⟨p,hP⟩ := nativePlacedSourceBudget_polynomial
  let total := p.comp (Polynomial.X+key+cipher)
  refine ⟨key,cipher,hCap,?_⟩
  intro gridScale timeScale hTime
  let budget : ℝ := ((total.eval 1 : ℕ) : ℝ)+(total.natDegree : ℝ)*(timeScale+1)
  obtain ⟨threshold,hThreshold⟩ := sourceLocalCpaSwitch_of_power hη hSecurity gridScale budget
  refine ⟨max 1 threshold,?_⟩
  intro μ hμ
  obtain ⟨hSecure,hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  refine ⟨hLoss,?_⟩
  intro n m L M first prep core sink axes reference hRef K C T body answer hLevel hExp hLocal hProtected
  apply nativePlacedSourceResidual_abs_le S (μ^b) L K C first prep core sink body answer axes reference hRef
    (Real.exp (budget*(μ : ℝ)^2)) (η μ) (hCap (μ^b) L) _ (hSecure L) hProtected
  intro word
  let bound := (Polynomial.X+key+cipher).eval M
  have hBound : bound = M+key.eval M+cipher.eval M := by simp only [bound,Polynomial.eval_add,Polynomial.eval_X]
  have hKey := show K ≤ key.eval M from evalNat_monotone key hLevel
  have hCipher := show C ≤ cipher.eval M from evalNat_monotone cipher hLevel
  have hM : M ≤ bound := by omega
  have hSize := hP first prep core sink K C (numInstr (body word)) bound
    ((hLocal word).trans hM) (by omega) (by omega)
  have hTotal : total.eval M = p.eval bound := by simp only [total,bound,Polynomial.eval_comp]
  have hTop := natPolynomial_eval_le_exp total ((le_max_left _ _).trans hμ) hTime hExp
  rw [hTotal] at hTop
  exact (by exact_mod_cast hSize : (_ : ℝ) ≤ p.eval bound).trans hTop

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage


set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- The independent original key and encryption choices are uniform.
Their normalized density weight is the square of the original cipher
amplitude used by the indexed ket operators. -/
noncomputable def nativeSourceCipherWeight (S : QFHEScheme) (κ L : ℕ) : ℝ :=
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹

theorem nativeSourceCipherWeight_sum (S : QFHEScheme) (κ L : ℕ) :
    (∑ _ : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L) = 1 := by
  simp only [RSPAttemptCipherCoins,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,nativeSourceCipherWeight]
  field_simp

theorem nativeSourceWeightedDyad {d : Type*} (w : ℝ) (hw : 0 ≤ w) (ψ : d → ℂ) :
    Matrix.vecMulVec ((Real.sqrt w : ℂ) • ψ) (star ((Real.sqrt w : ℂ) • ψ)) = w • Matrix.vecMulVec ψ (star ψ) := by
  ext x y
  simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul',
    Complex.star_def,Complex.conj_ofReal,Complex.real_smul]
  have hc : (Real.sqrt w : ℂ) * (Real.sqrt w : ℂ) = (w : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hw]
  rw [← hc]
  ring

/-- The original intervening tests and surplus attempts can sample
their fixed cipher advice outside the coherent raw-response sum. -/
theorem nativeSourceRealWindow_unretained_fixedCipher {n bits : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (history : List NativeSourcePublicRecord)
    (setup : RSPAttemptSetupCoins bits) (ψ : QState (nativeSourceWidth n k)) :
    let A := request history
    nativeUnretainedPublicTransform k S κ L first next decode request (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
      ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L •
        ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
          let seed := rspAttemptCoinsFromSections setup cipher
          let φ := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket A seed) A.secondMessage (u,v) ψ
          Finsupp.single (history++[nativeUnretainedPublicRecord S κ L first next decode A ((cipher.1,cipher.2,u),v)])
            (Matrix.vecMulVec φ (star φ)) := by
  intro A
  rw [nativeSourceRealWindow_unretained k S κ L first next decode request history ψ]
  let R := RSPAttemptCipherCoins S κ L × Qubits first.outW.length × Qubits next.outW.length
  let equiv : R ≃ NativeUnretainedAttemptRecord S κ L first next := {
    toFun := fun x => ((x.1.1,x.1.2,x.2.1),x.2.2)
    invFun := fun x => ((x.1.1,x.1.2.1),x.1.2.2,x.2)
    left_inv := by rintro ⟨⟨_,_⟩,_,_⟩; rfl
    right_inv := by rintro ⟨⟨_,_,_⟩,_⟩; rfl }
  rw [← equiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cipher _
  simp only [Fintype.sum_prod_type,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  let c := nativeSourceCipherWeight S κ L
  let seed := rspAttemptCoinsFromSections setup cipher
  let msg := rspAttemptFirstPacket A seed
  let raw := (cipher.1,cipher.2,u)
  let φ := nativeSourceFixedAttemptKet first next msg A.secondMessage (u,v) ψ
  let key := history++[nativeUnretainedPublicRecord S κ L first next decode A (raw,v)]
  let θ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) ψ raw
  let χ := response (some next) A.secondMessage θ (show Outcome (some next) from v)
  have hFirst : θ = (Real.sqrt c : ℂ) • response (some first) msg ψ (show Outcome (some first) from u) := rfl
  have hSecond : χ = (Real.sqrt c : ℂ) • φ := by
    unfold χ φ nativeSourceFixedAttemptKet
    have hAction (ξ : QState (nativeSourceWidth n k)) :
        answerOperator next A.secondMessage v *ᵥ ξ = response (some next) A.secondMessage ξ (show Outcome (some next) from v) :=
      answerOperator_apply next A.secondMessage v ξ
    rw [hFirst,← hAction,Matrix.mulVec_smul,hAction]
  change Finsupp.single key (Matrix.vecMulVec χ (star χ)) = c • Finsupp.single key (Matrix.vecMulVec φ (star φ))
  rw [hSecond,nativeSourceWeightedDyad c (by unfold c nativeSourceCipherWeight; positivity)]
  exact map_smul (Finsupp.lsingle (R := ℝ) key) c (Matrix.vecMulVec φ (star φ))

/-- The normalized original cipher coefficient multiplies one physical
first reply. The actual second response is linear in that coefficient. -/
theorem nativeSourceCompiledAttempt_fixedCipher {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (q : Question 9) (second : Str) (r : SourceRecord S κ L first) (v : Qubits next.outW.length) (ψ : QState n) :
    let msg := (nativeSourceOriginalPacket S κ L first q r).1
    response (some next) second
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r)
      (show Outcome (some next) from v) =
    (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) • nativeSourceFixedAttemptKet first next msg second (r.2.2,v) ψ := by
  intro msg
  let a : ℂ := Real.sqrt (nativeSourceCipherWeight S κ L)
  let f : QState n := response (some first) msg ψ (show Outcome (some first) from r.2.2)
  have hFirst : compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r = a • f := by
    rcases r with ⟨g,c,u⟩
    rfl
  have hNext (ξ : QState n) : answerOperator next second v *ᵥ ξ =
      response (some next) second ξ (show Outcome (some next) from v) := answerOperator_apply next second v ξ
  rw [hFirst,← hNext,Matrix.mulVec_smul,hNext]
  rfl

/-- A real retained reply pair records the true old answer and embeds
its live ket on the grown chart. The independent cipher weight is
outside this fixed branch's entire dyad. -/
theorem nativeSourceRealRetainedBranch_fixedCipher {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (v : Qubits next.outW.length) (ψ : QState n) :
    let q := preparationQuestion 9 axes
    let msg := (nativeSourceOriginalPacket S κ L first q r).1
    let chart := regularTagInputWire n
    let live := Steane.onRegister chart (nativeSourceFixedAttemptKet first next msg [] (r.2.2,v) ψ)
    let ket := Steane.onRegister chart (response (some next) []
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r)
      (show Outcome (some next) from v))
    Matrix.vecMulVec ket (star ket) = nativeSourceCipherWeight S κ L • Matrix.vecMulVec live (star live) := by
  intro q msg chart live ket
  have hReal := nativeSourceCompiledAttempt_fixedCipher S κ L first next q [] r v ψ
  let c := nativeSourceCipherWeight S κ L
  have hScale : ket = (Real.sqrt c : ℂ) • live := by
    unfold ket live
    rw [hReal]
    funext x
    simp only [Steane.onRegister,Pi.smul_apply,smul_eq_mul]
    split <;> first | rfl | simp only [mul_zero]
  rw [hScale,nativeSourceWeightedDyad c (by unfold c nativeSourceCipherWeight; positivity)]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceHistoryReality


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

/-- Tracing out the rest of the live chart preserves Hermiticity on
every protected original history. -/
theorem referenceMarginal_isHermitian {n m : ℕ} (e : Fin n ↪ Fin m)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) (h : ρ.IsHermitian) :
    (referenceMarginal e ρ).IsHermitian := by
  change (referenceMarginal e ρ)ᴴ = _
  ext x y
  simp only [Matrix.conjTranspose_apply,referenceMarginal,Matrix.of_apply,star_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact congrFun (congrFun h.eq _) _

private theorem cvqcPrivate21_trace_mul_isReal {X : Type*} [Fintype X] (E ρ : Matrix X X ℂ)
    (hE : E.IsHermitian) (hρ : ρ.IsHermitian) :
    (E*ρ).trace = ((E*ρ).trace.re : ℂ) := by
  have hc : star (E*ρ).trace = (E*ρ).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hρ.eq,hE.eq,Matrix.trace_mul_comm]
  have hi : (E*ρ).trace.im = 0 := (Complex.conj_eq_iff_im).mp hc
  apply Complex.ext
  · rfl
  · exact hi

/-- The complex chronological observable evaluates to its real part
on any Hermitian block family and Hermitian final effects. This includes
the difference of the two physical challenged contexts. -/
theorem nativeSourceHistoryObservableComplex_isReal (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ log, (effect log).IsHermitian)
    (x : NativeSourcePublicState n k) (hx : ∀ log, (x log).IsHermitian) :
    nativeSourceHistoryObservableComplex n k effect x =
      ((nativeSourceHistoryObservable n k effect x) : ℂ) := by
  rw [← nativeSourceHistoryObservableComplex_re]
  simp only [nativeSourceHistoryObservableComplex,Finsupp.lsum_apply,Finsupp.sum,LinearMap.coe_mk,
    AddHom.coe_mk,Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro log _
  exact cvqcPrivate21_trace_mul_isReal _ _ (hEffect log) (referenceMarginal_isHermitian _ _ (hx log))

end QSampVerif.HNTest.NativeLabel

end


