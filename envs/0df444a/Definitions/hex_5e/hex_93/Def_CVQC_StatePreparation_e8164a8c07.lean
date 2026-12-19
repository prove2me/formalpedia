-- Prove2me | Definitions.hex_5e.hex_93.Def_CVQC_StatePreparation_e8164a8c07
-- name    : CVQC_StatePreparation_e8164a8c07
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:22:54.196922+00:00
-- url     : https://prove2.me/theorems/5e93b2f9-2402-58a5-8516-81cef819b82d
-- title:
--   Source Low Path Operator Resampling
-- statement:
--   - **Source Low Path Operator Resampling.** Resampling the original pristine source labels and their axes changes the supplied plaintext bank, while preserving both original ciphertext operators on the exact common raw and retired record.
--   - **Source Low Computation Replies.** Refill the pristine first replies of one original fixed raw source cell. Its measured marked replies and all tag answers stay in the original raw and private tag coordinates.
--   - **Source Original Graph Axis Average.** The actual graph prefix takes its first-axis coins from the original retained attempt times, including marked positions in that prefix.
--   - **Source Pristine Computation Cells.** Build the original cell from one independent pristine computation word, with the original raw background and all tag tickets supplied.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceLowPathOperatorResampling](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLowPathOperatorResampling.lean), [Lem_QSampVerif_NativeSourceLowComputationReplies](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLowComputationReplies.lean), [Lem_QSampVerif_NativeSourceOriginalGraphAxisAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOriginalGraphAxisAverage.lean), [Lem_QSampVerif_NativeSourcePristineComputationCells](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePristineComputationCells.lean), [Lem_QSampVerif_NativeSourcePristineComputationReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePristineComputationReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLowPathOperatorResampling.lean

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

import Definitions.hex_cb.hex_f8.Def_CVQC_StatePreparation_71260a9ae4
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_16.hex_89.Def_CVQC_StatePreparation_144f7f97ee


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLowPathOperatorResampling


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

private abbrev cvqcPrivate1_Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

/-- Resampling the original pristine source labels and their axes
changes the supplied plaintext bank, while preserving both original
ciphertext operators on the exact common raw and retired record. -/
theorem withFreshLabels_orientationPathOperator
    (p : NativeSourceLowFixedPath P S κ L windows family) {K : ℕ} (hLen : windows.before.length = K)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ j, NativeSourceLowFreshLabel (family j))
    (D : Finset (Fin K)) (hD : ∀ i : Fin K, i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true)
    (hBefore : ∀ i : Fin windows.before.length, ∀ j ∈ (windows.before.get i).1, p.request j = request j)
    (hMarked : ∀ i : Fin windows.before.length, (family i).isSome = true →
      p.request (windows.before.get i).2 = request (windows.before.get i).2)
    (hAfter : ∀ j ∈ windows.after, p.request j = request j)
    (copied : Fin K → Bool) (right : Bool) :
    let q := p.withFreshLabels request fresh
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S κ L
      (nativeOriginalRetainedStep P windows false i.val)
    let J (w : NativeSourceLowFixedPath P S κ L windows family) (i : Fin K) :=
      (w.retained (Fin.cast hLen.symm i) right).ideal
    let B (w : NativeSourceLowFixedPath P S κ L windows family) (i : Fin K) :=
      (w.retained (Fin.cast hLen.symm i) right).marked
    let finish (w : NativeSourceLowFixedPath P S κ L windows family) := cast (congrArg (cvqcPrivate1_Density P.n) hLen) w.trailing.2
    nativeSourceOrientationPathOperator (J q) D I (B q) copied (finish q) =
      nativeSourceOrientationPathOperator (J p) D I (B p) copied (finish p) := by
  intro q I J B finish
  have hFinish : finish q = finish p :=
    congrArg (cast (congrArg (cvqcPrivate1_Density P.n) hLen)) (p.withFreshLabels_trailing request fresh hAfter).symm
  have hStage : nativeSourceFixedTagHistoryKraus (J q) D I (B q) copied =
      nativeSourceFixedTagHistoryKraus (J p) D I (B p) copied := by
    funext i
    let j := Fin.cast hLen.symm i
    by_cases hi : i ∈ D
    · have hMark : (family j).isSome = true := (hD i).mp hi
      have hOp : B q i = B p i :=
        p.withFreshLabels_retained_marked request fresh j right (hBefore j) (hMarked j hMark) hMark
      simp only [nativeSourceFixedTagHistoryKraus,if_pos hi,hOp]
    · have hNone : family j = none := by
        have hNot : ¬ (family j).isSome = true := fun h => hi ((hD i).mpr h)
        cases hFamily : family j <;> simp_all
      have hOp : (J q i).supplied (copied i) = (J p i).supplied (copied i) := by
        have h := p.withFreshLabels_retained_ideal request fresh j right (hBefore j) hNone
        change J q i = (J p i).withLabels _ at h
        rw [h,NativeSourceFixedIdealCall.withLabels_supplied]
      simp only [nativeSourceFixedTagHistoryKraus,if_neg hi,hOp]
  unfold nativeSourceOrientationPathOperator
  rw [hFinish,hStage]

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLowComputationReplies


set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 3100000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

/-- Refill the pristine first replies of one original fixed raw source
cell. Its measured marked replies and all tag answers stay in the
original raw and private tag coordinates. -/
noncomputable def computationReplies (p : NativeSourceLowFixedPath P S κ L windows family)
    (answer : Fin windows.before.length → Bool) : ∀ i, NativeSourceLowFreshLabel (family i) := fun i =>
  if h : family i = none then
    cast (congrArg NativeSourceLowFreshLabel h.symm)
      (Fin.cons (answer i) (Fin.tail (nativeSourceLowActiveKeptLabel (family i) (p.raw i).2)))
  else (nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family p.raw).2 i

/-- The new first reply in a pristine cell and every original tag
reply are read from their exact physical retained row. -/
theorem withComputationReplies_label (p : NativeSourceLowFixedPath P S κ L windows family)
    (request : ℕ → RSPAttemptRequest) (answer : Fin windows.before.length → Bool) (i : Fin windows.before.length) :
    let q := p.withFreshLabels request (p.computationReplies answer)
    let old := nativeSourceLowActiveKeptLabel (family i) (p.raw i).2
    nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 =
      if family i = none then Fin.cons (answer i) (Fin.tail old) else old := by
  intro q old
  by_cases hFamily : family i = none
  ·
    rw [if_pos hFamily]
    have h := p.withFreshLabels_raw_label request (p.computationReplies answer) i hFamily
    change nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 =
      cast (congrArg NativeSourceLowFreshLabel hFamily) (p.computationReplies answer i) at h
    rw [h]
    simp only [computationReplies,dif_pos hFamily,cast_cast,cast_eq]
    rfl
  ·
    have hMarked : (family i).isSome = true := by cases h : family i <;> simp_all
    rw [if_neg hFamily]
    exact congrArg (fun word => nativeSourceLowActiveKeptLabel (family i) word.2)
      (p.withFreshLabels_raw_marked request (p.computationReplies answer) i hMarked)

/-- Reticketing first requests and replies preserves all guards used
by the original post-source Bell and graph instruments. -/
theorem withComputationReplies_guards (p : NativeSourceLowFixedPath P S κ L windows family)
    {r N : ℕ} [NeZero r] (calibration defect : ℕ)
    (hFull : windows.before.length = r*r) (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N)
    (request : ℕ → RSPAttemptRequest) (answer : Fin windows.before.length → Bool)
    (hReq : sourceRequestPrepares p.request = sourceRequestPrepares request)
    (hTest : ∀ j, sourceRequestPrepares p.request j = false → p.request j = request j)
    (hAxes : ∀ (i : Fin windows.before.length) (j : Fin 8),
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (p.request (windows.before.get i).2) j.succ)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let q := p.withFreshLabels request (p.computationReplies answer)
    let left := (p.log (r*r)).withCheckedTags r marks tags
    let right := (q.log (r*r)).withCheckedTags r marks tags
    rspAttemptChecks calibration defect (r*r) right = rspAttemptChecks calibration defect (r*r) left ∧
    rspVerifierTagMessage r right = rspVerifierTagMessage r left ∧
    ∀ reply, rspTagReplyAccepted r right reply = rspTagReplyAccepted r left reply := by
  intro q left right
  have h := p.withFreshLabels_score_bellQuestion_of_requests calibration defect (r*r) N r hClock hKeep request
    (p.computationReplies answer) hReq hTest
  refine ⟨?_,?_,?_⟩
  · simp only [left,right,RSPAttemptLog.withCheckedTags_score]
    exact h.1
  · simp only [left,right,RSPAttemptLog.withCheckedTags_question]
    exact h.2
  · intro reply
    apply p.withFreshLabels_tagParity_of_requests hFull hClock hKeep request (p.computationReplies answer)
      hReq hAxes marks tags reply
    intro i j
    rw [p.withComputationReplies_label request answer i]
    split <;> rfl

/-- The source reference used by both physical graph arms carries the
same original tag and input density across first-port reticketing. -/
theorem withComputationReplies_referenceAux (p : NativeSourceLowFixedPath P S κ L windows family)
    {r N : ℕ} [NeZero r] (hFull : windows.before.length = r*r) (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N)
    (request : ℕ → RSPAttemptRequest) (answer : Fin windows.before.length → Bool)
    (hReq : sourceRequestPrepares p.request = sourceRequestPrepares request)
    (hAxes : ∀ (i : Fin windows.before.length) (j : Fin 8),
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (p.request (windows.before.get i).2) j.succ)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (copied : Fin (r*r) → Bool)
    (side : Bool) :
    let q := p.withFreshLabels request (p.computationReplies answer)
    ∀ (hp : r*r ≤ (p.log (r*r)).retained.length) (hq : r*r ≤ (q.log (r*r)).retained.length),
    let left := {p.orientationHistory hFull hp input hInput side with copied := copied}
    let right := {q.orientationHistory hFull hq input hInput side with copied := copied}
    (∀ v (j : Fin 8), right.graphLabels marks a v j.succ = left.graphLabels marks a v j.succ) ∧
      right.computationReferenceAux marks a = left.computationReferenceAux marks a := by
  intro q hp hq left right
  have hTags := p.withFreshLabels_tagLabels_of_requests hFull hClock hKeep request (p.computationReplies answer)
    hReq hAxes marks a (by
      intro i j
      rw [p.withComputationReplies_label request answer i]
      split <;> rfl)
  have hLabel (v : RSPTagVertex r) (j : Fin 8) : right.labels marks a v j.succ = left.labels marks a v j.succ := by
    by_cases hv : v ∈ marks
    · simp only [NativeSourceOrientationHistory.labels,if_pos hv]
    · simp only [NativeSourceOrientationHistory.labels,if_neg hv,Fin.cons_succ]
      exact congrFun hTags (v,j)
  exact ⟨hLabel,right.computationReferenceAux_eq left marks a rfl rfl (fun x => hLabel x.1 x.2)⟩

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAxisAverage


set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

noncomputable section

private abbrev cvqcPrivate3_KeepTest (bits : ℕ) := Qubits bits × Qubits (bits+120)

/-- The actual graph prefix takes its first-axis coins from the original
retained attempt times, including marked positions in that prefix. -/
def nativeSourceOriginalGraphAxisClock (pick : ℕ → Bool) (K N m : ℕ) :
    Fin (min m (rspSourceKeepWindows pick K N).before.length) ↪ Fin N :=
  (Fin.castLEEmb (Nat.min_le_right _ _)).trans (nativeSourceRetainedAttemptEmbedding pick K N)

theorem nativeSourceOriginalGraphAxisClock_attempt (pick : ℕ → Bool) (K N m : ℕ)
    (i : Fin (min m (rspSourceKeepWindows pick K N).before.length)) :
    (nativeSourceOriginalGraphAxisClock pick K N m i).val =
      ((rspSourceKeepWindows pick K N).before.get (i.castLE (Nat.min_le_right _ _))).2 := rfl

/-- Average the original setup by first fixing the keep/test field,
then averaging the independently sampled graph first-axis field and
its exact complement at those original retained attempt times. -/
theorem nativeSourceSetupComputation_originalGraphAverage {S : QFHEScheme} {κ L bits N : ℕ}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (calibration defect m : ℕ) (modes : List RSPComputationMode)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (tags : Fin N → Fin 8 → Axis)
    (read : (Fin N → NativeSourceSetupWithoutTags bits) → Y) :
    let B := Fin N → cvqcPrivate3_KeepTest bits
    let pick (bg : B) := rspIndexedChoice calibration modes.length defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N (fun i => (bg i,fun _ => false)) tags) cipher)
    let I (bg : B) := Fin (min m (rspSourceKeepWindows (pick bg) modes.length N).before.length)
    let e (bg : B) := nativeSourceOriginalGraphAxisClock (pick bg) modes.length N m
    let Other (bg : B) := {j : Fin N // j ∉ Set.range (e bg)}
    (Fintype.card (Fin N → NativeSourceSetupWithoutTags bits) : ℂ)⁻¹ • ∑ tape, read tape =
      (Fintype.card B : ℂ)⁻¹ • ∑ bg : B,
        (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹ • ∑ active : I bg → Qubits 2,
          (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹ • ∑ other : Other bg → Qubits 2,
            read (fun i => (bg i,(nativeSourceComputationTicketSplit (e bg)).symm (active,other) i)) := by
  intro B pick I e Other
  let Setup := Fin N → NativeSourceSetupWithoutTags bits
  let Ax := Fin N → Qubits 2
  let split : Setup ≃ B × Ax := Equiv.arrowProdEquivProdArrow _ _ _
  have hCard : Fintype.card Setup = Fintype.card B * Fintype.card Ax := by
    rw [Fintype.card_congr split, Fintype.card_prod]
  let value (bg : B) (a : I bg → Qubits 2) (b : Other bg → Qubits 2) :=
    read (fun i => (bg i,(nativeSourceComputationTicketSplit (e bg)).symm (a,b) i))
  have hSplit : (∑ tape : Setup, read tape) = ∑ bg : B, ∑ a, ∑ b, value bg a b := by
    refine (nativeSourceSetupComputation_sum e read).trans (Finset.sum_congr rfl fun bg _ => ?_)
    exact Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)
  have hEach (bg : B) : Fintype.card Ax = Fintype.card (I bg → Qubits 2) * Fintype.card (Other bg → Qubits 2) := by
    rw [Fintype.card_congr (nativeSourceComputationTicketSplit (e bg)),Fintype.card_prod]
  let cB := (Fintype.card B : ℂ)⁻¹
  let cA := (Fintype.card Ax : ℂ)⁻¹
  have hScale : (Fintype.card Setup : ℂ)⁻¹ = cB*cA := by
    rw [hCard,Nat.cast_mul,mul_inv_rev,mul_comm]
  change (Fintype.card Setup : ℂ)⁻¹ • (∑ tape : Setup, read tape) = cB • ∑ bg : B,
    (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹ • ∑ a : I bg → Qubits 2,
      (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹ • ∑ b : Other bg → Qubits 2, value bg a b
  rw [hSplit,hScale,← smul_smul,Finset.smul_sum]
  refine congrArg (cB • ·) (Finset.sum_congr rfl fun bg _ => ?_)
  have hScaleBg : cA = (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹ * (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹ := by
    unfold cA
    rw [hEach bg,Nat.cast_mul,mul_inv_rev,mul_comm]
  rw [hScaleBg,← smul_smul,Finset.smul_sum]

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePristineComputationCells


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

private abbrev cvqcPrivate4_Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

/-- Build the original cell from one independent pristine computation
word, with the original raw background and all tag tickets supplied. -/
noncomputable def nativeSourcePristineComputationCell {S : QFHEScheme} {κ L N r : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (_raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (_tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (_outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (_unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (_checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    (NativeSourcePristineSite r marks → Bool) → NativeSourceLowFixedPath P S κ L windows family :=
  fun family hMarked raw tail outside unchecked checked comp =>
    let chart := nativeSourcePristineLabelEquiv r marks
    let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks (nativeSourcePristineRetainedOrder pick hLen) family hMarked
    let split := nativeSourceLowWindowLabelsSplit P S κ L (rspSourceKeepWindows pick (r*r) N) reference family
    let tickets := nativeSourceExactTagTicketSplit (nativeSourcePristineAttemptEmbedding marks pick N hLen)
    let privateChoice := chart.symm ((checked,unchecked),comp)
    let fresh := pristine.symm (fun v => (privateChoice v).2)
    ⟨request (tickets.symm ((fun v => (privateChoice v).1),outside)),decode,anchor,reference,
      split.symm (raw,fresh),tail⟩

/-- The first pristine answers of one original source cell may be varied
independently before the Bell round. The actual requests, raw background
and both rectangular source arms are common to all of those answers. -/
theorem nativeSourcePristineLowCell_sameComputationOperators {S : QFHEScheme} {κ L N r : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (left right : NativeSourcePristineSite r marks → Bool),
    let path := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail outside unchecked checked
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (first i.val)
    let ops (comp : NativeSourcePristineSite r marks → Bool) (copied : Fin (r*r) → Bool) (side : Bool) :=
      nativeSourceOrientationPathOperator (fun i => ((path comp).retained (Fin.cast hLen.symm i) side).ideal)
        D I (fun i => ((path comp).retained (Fin.cast hLen.symm i) side).marked) copied
        (cast (congrArg (cvqcPrivate4_Density P.n) hLen) (path comp).trailing.2)
    (path left).request = (path right).request ∧ (∀ copied side, ops left copied side = ops right copied side) ∧
    ∀ (_hPrepares : sourceRequestPrepares (path left).request = pick)
      (hLeft : r*r ≤ ((path left).log (r*r)).retained.length)
      (hRight : r*r ≤ ((path right).log (r*r)).retained.length),
    let L := (path left).log (r*r)
    let R := (path right).log (r*r)
    (∀ v : NativeSourcePristineSite r marks,
      let l := keptAtTagVertex r L hLeft v.val
      let r := keptAtTagVertex r R hRight v.val
      l.axes = r.axes ∧ l.label 0 = left v ∧ r.label 0 = right v) ∧
    (∀ (assignment : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (p : RSPTagVertex r × Fin 8), p.1 ∉ marks →
      rspTagPrivateLabel r (L.withCheckedTags r marks assignment) p =
        rspTagPrivateLabel r (R.withCheckedTags r marks assignment) p) ∧
    (∀ C₀ d, rspAttemptChecks C₀ d (r*r) (L.withCheckedTags r marks checked) =
        rspAttemptChecks C₀ d (r*r) (R.withCheckedTags r marks checked)) ∧
    rspVerifierTagMessage r (L.withCheckedTags r marks checked) = rspVerifierTagMessage r (R.withCheckedTags r marks checked) ∧
    ∀ reply, rspTagReplyAccepted r (L.withCheckedTags r marks checked) reply =
      rspTagReplyAccepted r (R.withCheckedTags r marks checked) reply := by
  intro windows first next e order family hMarked raw tail outside unchecked checked left right path D I ops
  let chart := nativeSourcePristineLabelEquiv r marks
  let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order family hMarked
  let split := nativeSourceLowWindowLabelsSplit P S κ L windows reference family
  let tickets := nativeSourceExactTagTicketSplit e
  let privateChoice (comp : NativeSourcePristineSite r marks → Bool) := chart.symm ((checked,unchecked),comp)
  let fresh (comp : NativeSourcePristineSite r marks → Bool) := pristine.symm (fun v => (privateChoice comp v).2)
  have hAxes := (nativeSourcePristineLabelEquiv_comp_resample r marks checked unchecked left right).1
  have hReq : (path left).request = (path right).request :=
    congrArg (fun x => request (tickets.symm (x,outside))) (funext hAxes)
  have hReplay (w : NativeSourcePristineSite r marks → Bool) : (path left).withFreshLabels (path w).request (fresh w) = path w := by
    let form (records : ∀ i : Fin windows.before.length, NativeSourceLowActiveWindowRaw P S κ L i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)) : NativeSourceLowFixedPath P S κ L windows family :=
      ⟨(path w).request,decode,anchor,reference,records,tail⟩
    have hRaw := congrArg Prod.fst (split.apply_symm_apply (raw,fresh left))
    exact congrArg (fun x => form (split.symm (x,fresh w))) hRaw
  have hD (i : Fin (r*r)) : i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true := by
    have hOrder : order.symm (Fin.cast hLen.symm i) = (rspTagVertexOrder r).symm i := rfl
    rw [hMarked,hOrder]
    constructor
    · rintro hi
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hi
      simpa only [← he,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hv
    · intro hi
      exact Finset.mem_map.mpr ⟨_,hi,(rspTagVertexOrder r).apply_symm_apply i⟩
  refine ⟨hReq,?_,?_⟩
  · intro copied side
    have hEq := (path left).withFreshLabels_orientationPathOperator hLen (path right).request (fresh right) D hD
      (fun _ j _ => congrFun hReq j) (fun i _ => congrFun hReq (windows.before.get i).2)
      (fun j _ => congrFun hReq j) copied side
    rw [hReplay right] at hEq
    exact hEq.symm
  · intro hPrepares hLeft hRight leftLog rightLog
    let idx (v : RSPTagVertex r) := Fin.cast hLen.symm (rspTagVertexOrder r v)
    let clock (v : RSPTagVertex r) := (windows.before.get (idx v)).2
    have hOrder (v : RSPTagVertex r) : order v = idx v := rfl
    have hNo (v : NativeSourcePristineSite r marks) : family (order v.val) = none := by
      cases hf : family (order v.val) with
      | none => rfl
      | some f =>
        have hTrue : (family (order v.val)).isSome = true := by rw [hf]; rfl
        exact False.elim (v.property (by simpa only [Equiv.symm_apply_apply] using (hMarked _).mp hTrue))
    have hRawWord (w : NativeSourcePristineSite r marks → Bool) (v : NativeSourcePristineSite r marks) :
        nativeSourceLowActiveKeptLabel (family (order v.val)) ((path w).raw (order v.val)).2 = (privateChoice w v).2 := by
      have h := (path left).withFreshLabels_raw_label (path w).request (fresh w) (order v.val) (hNo v)
      rw [hReplay w] at h
      exact h.trans (nativeSourceLowFreshLabelsPristineOfOrder_fill marks order family hMarked
        (fun u => (privateChoice w u).2) v (hNo v))
    have hRow (w : NativeSourcePristineSite r marks → Bool) (hW : sourceRequestPrepares (path w).request = pick)
        (hw : r*r ≤ ((path w).log (r*r)).retained.length) (v : NativeSourcePristineSite r marks) :
        keptAtTagVertex r ((path w).log (r*r)) hw v.val =
          ⟨clock v.val,sourceRequestAxes ((path w).request (clock v.val)),(privateChoice w v).2⟩ := by
      have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (path w).request) (r*r) N := by
        rw [hW]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      have h := (path w).retainedRow hLen (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule hw v.val
      have hWord := hRawWord w v
      rw [hOrder] at hWord
      exact h.trans (congrArg (RSPRetainedPreparation.mk (clock v.val) (sourceRequestAxes ((path w).request (clock v.val)))) hWord)
    have hL (v : NativeSourcePristineSite r marks) := hRow left hPrepares hLeft v
    have hR (v : NativeSourcePristineSite r marks) := hRow right ((congrArg sourceRequestPrepares hReq).symm.trans hPrepares) hRight v
    have hExact := nativeSourcePristineLabelEquiv_comp_resample r marks checked unchecked left right
    have hClock : windows.flatten = List.range N := (rspSourceKeepWindows_spec pick (r*r) N).2
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (path left).request) (r*r) N := by
      rw [hPrepares]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    refine ⟨fun v => ?_,?_,?_,?_,?_⟩
    · rw [hL v,hR v]
      exact ⟨congrArg (fun req => sourceRequestAxes (req (clock v.val))) hReq,hExact.2.2.1 v,hExact.2.2.2 v⟩
    · rintro assignment ⟨v,j⟩ hv
      have hTag : rspTagPrivateLabel r leftLog (v,j) = rspTagPrivateLabel r rightLog (v,j) := by
        rw [rspTagPrivateLabel_kept r leftLog hLeft,rspTagPrivateLabel_kept r rightLog hRight,hL ⟨v,hv⟩,hR ⟨v,hv⟩]
        exact Prod.ext (congrFun (congrArg (fun req => sourceRequestAxes (req (clock v))) hReq) j.succ)
          (hExact.2.1 ⟨v,hv⟩ j)
      rw [RSPAttemptLog.withCheckedTags_tag r marks leftLog assignment hLeft,
        RSPAttemptLog.withCheckedTags_tag r marks rightLog assignment hRight,hTag]
    · intro C₀ d
      have h := (path left).withFreshLabels_score_bellQuestion C₀ d (r*r) N r hClock hSchedule
        (path right).request (fresh right) hReq
      dsimp only at h
      rw [hReplay right] at h
      rw [RSPAttemptLog.withCheckedTags_score,RSPAttemptLog.withCheckedTags_score]
      exact h.1.symm
    · have h := (path left).withFreshLabels_score_bellQuestion 0 0 (r*r) N r hClock hSchedule
        (path right).request (fresh right) hReq
      dsimp only at h
      rw [hReplay right] at h
      rw [RSPAttemptLog.withCheckedTags_question,RSPAttemptLog.withCheckedTags_question]
      exact h.2.symm
    · intro reply
      have hAnswers (i : Fin windows.before.length) (j : Fin 8) :
          nativeSourceLowActiveKeptLabel (family i) ((path right).raw i).2 j.succ =
            nativeSourceLowActiveKeptLabel (family i) ((path left).raw i).2 j.succ := by
        by_cases hMark : (family i).isSome = true
        · have h := (path left).withFreshLabels_raw_marked (path right).request (fresh right) i hMark
          let tag (w : NativeSourceLowFixedPath P S κ L windows family) :=
            nativeSourceLowActiveKeptLabel (family i) (w.raw i).2 j.succ
          have hRead := congrArg (fun z => nativeSourceLowActiveKeptLabel (family i) z.2 j.succ) h
          exact (congrArg tag (hReplay right)).symm.trans hRead
        · have hv : order.symm i ∉ marks := fun h => hMark ((hMarked i).mpr h)
          let v : NativeSourcePristineSite r marks := ⟨order.symm i,hv⟩
          have hIdx : order v.val = i := order.apply_symm_apply i
          let tag (w : NativeSourceLowFixedPath P S κ L windows family) (i₀ : Fin windows.before.length) :=
            nativeSourceLowActiveKeptLabel (family i₀) (w.raw i₀).2 j.succ
          have hL := (congrArg (tag (path left)) hIdx).symm.trans (congrFun (hRawWord left v) j.succ)
          have hR := (congrArg (tag (path right)) hIdx).symm.trans (congrFun (hRawWord right v) j.succ)
          exact hR.trans ((hExact.2.1 v j).symm.trans hL.symm)
      have h := (path left).withFreshLabels_tagParity hLen hClock hSchedule
        (path right).request (fresh right) hReq marks checked reply
      dsimp only at h
      rw [hReplay right] at h
      exact (h hAnswers).symm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePristineComputationReference


set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 13300

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement Distillation
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder

private abbrev cvqcPrivate5_Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

private noncomputable def cvqcPrivate5_copiedSourceCellOrientation
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (side : Bool) :
    NativeSourceOrientationHistory S κ L P.n r (fun i => NativeSourceMarkedSideKrausIndex S κ L
      (nativeOriginalRetainedStep P windows false i.val)) :=
  {path.orientationHistory hLen hKeep input hInput side with copied := copied}

private theorem cvqcPrivate5_copiedSourceCellOrientation_row
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (side : Bool) (v : RSPTagVertex r) :
    let X := cvqcPrivate5_copiedSourceCellOrientation path hLen hKeep input hInput copied side
    keptAtTagVertex r X.log X.kept v = keptAtTagVertex r (path.log (r*r)) hKeep v := rfl

private theorem cvqcPrivate5_copiedSourceCellOrientation_orientation
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (side : Bool) (marks : Finset (RSPTagVertex r)) :
    (cvqcPrivate5_copiedSourceCellOrientation path hLen hKeep input hInput copied side).orientation marks =
      (fun v => if v ∈ marks then false else copied (rspTagVertexOrder r v)) := rfl

private theorem cvqcPrivate5_copiedSourceCellOrientation_input
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (side : Bool) :
    (cvqcPrivate5_copiedSourceCellOrientation path hLen hKeep input hInput copied side).input = input := rfl

/-- A fixed original raw source cell has precisely the mixed reference
obtained by resampling its actual pristine first answers. The tag
reference, copied orientation and full original ciphertext responses
are those of the same cell for either physical operator arm. -/
theorem nativeSourcePristineLowCell_computationReference {S : QFHEScheme} {κ L N r : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (checked assignment : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let C := NativeSourcePristineSite r marks → Bool
    let path := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail outside unchecked checked
    let base : C := fun _ => false
    sourceRequestPrepares (path base).request = pick →
    ∀ (hKeep : ∀ w : C, r*r ≤ ((path w).log (r*r)).retained.length)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
      (copied : Fin (r*r) → Bool) (side : Bool),
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (first i.val)
    let X (w : C) : NativeSourceOrientationHistory S κ L P.n r I :=
      cvqcPrivate5_copiedSourceCellOrientation (path w) hLen (hKeep w) input hInput copied side
    let T (w : C) : cvqcPrivate5_Density P.n (r*r) := cast (congrArg (cvqcPrivate5_Density P.n) hLen) (path w).trailing.2
    nativeSourcePristineAnswerReferenceEq marks assignment X T ∧
      ∀ calibration defect, nativeSourcePristineScoredReferenceEq marks assignment X T calibration defect := by
  intro windows first next e order family hMarked raw tail outside unchecked checked assignment C path base hPrepares
    hKeep input hInput copied side I X T
  have hSame (w : C) := nativeSourcePristineLowCell_sameComputationOperators (S := S) (κ := κ) (L := L)
    P pick reference marks hLen decode anchor request family hMarked raw tail outside unchecked checked base w
  have hRows (w : C) := (hSame w).2.2 hPrepares (hKeep base) (hKeep w)
  have hTags (w : C) (p : RSPTagVertex r × Fin 8) :
      (X w).labels marks assignment p.1 p.2.succ = (X base).labels marks assignment p.1 p.2.succ := by
    by_cases hv : p.1 ∈ marks
    · simp only [NativeSourceOrientationHistory.labels,if_pos hv]
    · simp only [NativeSourceOrientationHistory.labels,if_neg hv,Fin.cons_succ,Prod.eta]
      change rspTagPrivateLabel r (((path w).log (r*r)).withCheckedTags r marks assignment) p =
        rspTagPrivateLabel r (((path base).log (r*r)).withCheckedTags r marks assignment) p
      exact ((hRows w).2.1 assignment p hv).symm
  have hOrient (w : C) : (X w).orientation marks = (X base).orientation marks :=
    (cvqcPrivate5_copiedSourceCellOrientation_orientation (path w) hLen (hKeep w) input hInput copied side marks).trans
      (cvqcPrivate5_copiedSourceCellOrientation_orientation (path base) hLen (hKeep base) input hInput copied side marks).symm
  have hReference : nativeSourcePristineAnswerReferenceEq marks assignment X T := by
    refine nativeSourceOrientationReference_averageRetainedAnswers marks assignment X T ?_ ?_ hOrient ?_
    · intro w
      have hOp := (hSame w).2.1 copied side
      apply funext
      intro p
      exact congrArg (fun f => (f p).submatrix id (nativeSourceMajorityOperatorBasis P.n r)) hOp.symm
    · intro w
      have hLeft : (X w).input = input :=
        cvqcPrivate5_copiedSourceCellOrientation_input (path w) hLen (hKeep w) input hInput copied side
      have hRight : (X base).input = input :=
        cvqcPrivate5_copiedSourceCellOrientation_input (path base) hLen (hKeep base) input hInput copied side
      exact (X w).computationReferenceAux_eq (X base) marks assignment (hLeft.trans hRight.symm) (hOrient w) (hTags w)
    · intro w v
      have hBase := cvqcPrivate5_copiedSourceCellOrientation_row (path base) hLen (hKeep base) input hInput copied side v.val
      have hWord := cvqcPrivate5_copiedSourceCellOrientation_row (path w) hLen (hKeep w) input hInput copied side v.val
      change (keptAtTagVertex r (X base).log (X base).kept v.val).axes =
        (keptAtTagVertex r (X w).log (X w).kept v.val).axes ∧
        (keptAtTagVertex r (X w).log (X w).kept v.val).label 0 = w v
      change keptAtTagVertex r (X base).log (X base).kept v.val = _ at hBase
      change keptAtTagVertex r (X w).log (X w).kept v.val = _ at hWord
      rw [hBase,hWord]
      have h := (hRows w).1 v
      exact ⟨h.1,h.2.2⟩
  refine ⟨hReference,fun calibration defect => ?_⟩
  refine nativeSourcePristineScoredReferenceEq_of_scoreIndependent marks assignment X T calibration defect hReference ?_
  intro w
  simp only [RSPAttemptLog.withCheckedTags_score]
  change rspAttemptChecks calibration defect (r*r) ((path w).log (r*r)) =
    rspAttemptChecks calibration defect (r*r) ((path base).log (r*r))
  simpa only [RSPAttemptLog.withCheckedTags_score] using ((hRows w).2.2.1 calibration defect).symm

/-- The reference score of one original source cell after its pristine
first answers have been averaged into the computation register. -/
noncomputable def nativeSourceScoredMixedComputationReferenceMass
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (calibration defect : ℕ) (side : Bool) : ℝ :=
  let X (s : Fin (r*r) → Bool) := cvqcPrivate5_copiedSourceCellOrientation p hLen hKeep input hInput s side
  let T : cvqcPrivate5_Density P.n (r*r) := cast (congrArg (cvqcPrivate5_Density P.n) hLen) p.trailing.2
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  ∑ a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel,
    ∑ s : Fin (r*r) → Bool, nativeSourceFixedOrientationWeight D *
      if rspAttemptChecks calibration defect (r*r) ((p.log (r*r)).withCheckedTags r marks a) then
        ∑ j, refMass (liveReference (RSPTagVertex r → Bool) ((X s).computationReferenceAux marks a))
          ((X s).computationReferenceOperator marks T j)
      else 0

/-- Resolve the exact original source reference on one cell into its
mixed computation budget. This sum retains all original checked tags
and copied orientations and uses the score of the same raw path. -/
theorem nativeSourcePristineLowCell_averageScoredReference {S : QFHEScheme} {κ L N r : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let C := NativeSourcePristineSite r marks → Bool
    let path := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail outside unchecked checked
    let base : C := fun _ => false
    sourceRequestPrepares (path base).request = pick →
    ∀ (hKeep : ∀ w : C, r*r ≤ ((path w).log (r*r)).retained.length)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
      (calibration defect : ℕ) (side : Bool),
    (Fintype.card C : ℝ)⁻¹ * ∑ w : C,
      (path w).scoredSourceReferenceMass hLen (hKeep w) input hInput marks calibration defect (r*r) side =
    nativeSourceScoredMixedComputationReferenceMass (path base) hLen (hKeep base) input hInput marks calibration defect side := by
  intro windows first next e order family hMarked raw tail outside unchecked checked C path base hPrepares
    hKeep input hInput calibration defect side
  let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
  let Orient := Fin (r*r) → Bool
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let W := nativeSourceFixedOrientationWeight D
  let mass (w : C) := (path w).scoredSourceReferenceMass hLen (hKeep w) input hInput marks calibration defect (r*r) side
  let X (s : Orient) (w : C) := cvqcPrivate5_copiedSourceCellOrientation (path w) hLen (hKeep w) input hInput s side
  let T (w : C) : cvqcPrivate5_Density P.n (r*r) := cast (congrArg (cvqcPrivate5_Density P.n) hLen) (path w).trailing.2
  let passed (a : A) (w : C) := rspAttemptChecks calibration defect (r*r) (((path w).log (r*r)).withCheckedTags r marks a)
  let rawMass (a : A) (s : Orient) (w : C) :=
    if passed a w then ((X s w).signedCoreDensity marks a (X s w).defect (T w)).trace.re else 0
  let c := (Fintype.card C : ℝ)⁻¹
  have hRaw (w : C) : mass w = ∑ a : A, ∑ s : Orient, W * rawMass a s w := by
    unfold mass
    rw [NativeSourceLowFixedPath.scoredSourceReferenceMass_orientationHistory]
    unfold nativeSourceScoredCopiedReferenceMass
    refine Finset.sum_congr rfl fun a _ => ?_
    have he : rspAttemptChecks calibration defect (r*r)
        (((path w).orientationHistory hLen (hKeep w) input hInput side).log.withCheckedTags r marks a) = passed a w := rfl
    rw [he]
    cases ha : passed a w <;> simp only [rawMass,ha,Bool.false_eq_true,if_false,if_true,mul_zero,Finset.sum_const_zero]
    all_goals rfl
  have hMix (a : A) (s : Orient) : nativeSourcePristineScoredReferenceEq marks a (X s) T calibration defect :=
    (nativeSourcePristineLowCell_computationReference (S := S) (κ := κ) (L := L) P pick reference marks hLen
      decode anchor request family hMarked raw tail outside unchecked checked a hPrepares hKeep input hInput s side).2
      calibration defect
  change c * (∑ w : C, mass w) = _
  simp only [hRaw,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (w : C) (a : A) => ∑ s : Orient, c * (W * rawMass a s w))]
  unfold nativeSourceScoredMixedComputationReferenceMass
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (f := fun (w : C) (s : Orient) => c * (W * rawMass a s w))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_left_comm c W,← Finset.mul_sum]
  exact congrArg (W * ·) (hMix a s)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end


