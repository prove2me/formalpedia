-- Prove2me | Definitions.hex_89.hex_41.Def_CVQC_StatePreparation_6484c888ce
-- name    : CVQC_StatePreparation_6484c888ce
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T22:25:39.915076+00:00
-- url     : https://prove2.me/theorems/8941264b-e8f3-5159-a665-161b89da6f2e
-- title:
--   Cross-consistency and EPR basis laws for Hadamard–nonlocality tests
-- statement:
--   - **HN Source Cross Consistency.** A literal parity comparison and its first-marginal consistency check compare the same two physical observables after any framed source question.
--   - **HN Basis Outcome Tensor.** The first eleven measured/output coordinates and the copied report uniquely determine a surviving basis outcome.
--   - **HN Control X Soundness.** The three literal X-control comparisons certify the product of the prover's R and control-X observables on every framed first question.
--   - **HN Basis EPR Product.** The local Born factor on one of the original shared EPR pairs.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNSourceCrossConsistency](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceCrossConsistency.lean), [Lem_QSampVerif_HNBasisOutcomeTensor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNBasisOutcomeTensor.lean), [Lem_QSampVerif_HNControlXSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNControlXSoundness.lean), [Lem_QSampVerif_HNBasisEPRProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNBasisEPRProduct.lean), [Lem_QSampVerif_HNControlZTrials](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNControlZTrials.lean), [Lem_QSampVerif_HNSourceCombinationHiding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceCombinationHiding.lean), [Lem_QSampVerif_HNBellOverlapSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNBellOverlapSupport.lean), [Lem_QSampVerif_HNCombinationSwitching](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCombinationSwitching.lean), [Lem_QSampVerif_HNConjugationLeafSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationLeafSoundness.lean), [Lem_QSampVerif_HNNativeParityTensor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeParityTensor.lean), [Lem_QSampVerif_HNNativeProbeKernel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeProbeKernel.lean), [Lem_QSampVerif_HNConjugationSwitching](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationSwitching.lean), [Lem_QSampVerif_HNControlledCombination](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNControlledCombination.lean), [Lem_QSampVerif_HNHonestBellScores](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestBellScores.lean), [Lem_QSampVerif_HNHonestCHSHScore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestCHSHScore.lean), [Lem_QSampVerif_HNParityWithAuxiliaries](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNParityWithAuxiliaries.lean), [Lem_QSampVerif_HNPauliPhaseAlgebra](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPauliPhaseAlgebra.lean), [Lem_QSampVerif_HNConjugationWords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationWords.lean), [Lem_QSampVerif_HNHonestSmallLarge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestSmallLarge.lean), [Lem_QSampVerif_HNLargeParityProducts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNLargeParityProducts.lean), [Lem_QSampVerif_HNNativeObservableMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeObservableMatrices.lean), [Lem_QSampVerif_HNPerfectBasisScore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPerfectBasisScore.lean), [Lem_QSampVerif_HNPhaseSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPhaseSoundness.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceCrossConsistency.lean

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

import Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
import Definitions.hex_16.hex_3c.Def_CVQC_StatePreparation_acb4759610
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_6b.hex_65.Def_CVQC_StatePreparation_4881654e63
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceCrossConsistency


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- A literal parity comparison and its first-marginal consistency check
compare the same two physical observables after any framed source question. -/
theorem sourceCrossConsistency_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (T : Trial 9) (ε η : ℝ) (budget : ℕ)
    (q : Question 9) (hFit : q.jointSize ≤ 3) (hFirst : T.first.jointSize ≤ 3)
    (mask₁ mask₂ : List (Fin B.outW.length)) :
    let C := wrapConsistency T true false
    let ℓ := Question.frameWidth 9
    let ψ := runLayered prep (zeroState n)
    let read₁ := parityReport (mask₁.map Fin.val)
    let read₂ := parityReport (mask₂.map Fin.val)
    let U := B.responseSign T.first.code read₁
    let V := B.responseSign T.second.code read₂
    (∀ lab r, C.acceptsReport lab r = true → read₁ r = read₁ lab) →
    (∀ lab r, T.acceptsReport lab r = true → read₂ r = read₁ lab) →
    bornWeight ψ - (C.questionSet ℓ decode).testScore S κ L first B ψ ≤ ε →
    bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ ε →
    numInstr (B.nativeParityReflection T.first.code mask₁) + numInstr (B.nativeParityReflection T.second.code mask₂) ≤ budget →
    SourceDifferenceHiding S κ L first prep budget η →
    sourceQuestionError S κ L first prep q (U - V) ≤ 16 * ε + 4 * η := by
  dsimp only
  let C := wrapConsistency T true false
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let msg := T.first.fixedCode ℓ
  let read₁ := parityReport (mask₁.map Fin.val)
  let read₂ := parityReport (mask₂.map Fin.val)
  let U := B.responseSign T.first.code read₁
  let V := B.responseSign T.second.code read₂
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first msg ψ
  let lab (r : R) := decodedLabel S κ L ℓ r msg decode
  let err (w : Str) (pred : Str → Bool) (r : R) := bornWeight
    ((1 - B.responseEffect w (fun z => decide (pred z = read₁ (lab r)))) *ᵥ φ r)
  intro hCheck₁ hCheck₂ hLoss₁ hLoss₂ hSize hHide
  have hLen : (T.first.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length T.first hFirst
  have hErr (P : Trial 9) (hP : P.first = T.first) (read : Str → Bool)
      (hCheck : ∀ a b, P.acceptsReport a b = true → read b = read₁ a) :
      (∑ r, err P.second.code read r) ≤ bornWeight ψ - (P.questionSet ℓ decode).testScore S κ L first B ψ := by
    let loss (q' : Question 9) :=
      let p := q'.fixedCode ℓ
      ∑ r : CompiledCHSHRecord S κ L p.length first.outW.length,
        bornWeight ((1 - B.responseEffect P.second.code (fun z =>
          decide (read z = read₁ (decodedLabel S κ L p.length r p decode)))) *ᵥ
          compiledCHSHFirstState S κ L p.length first p ψ r)
    have h := fixedTrial_mismatch_defect_le P S κ L ℓ first B ψ decode (fun a b => decide (read b = read₁ a))
      (fun a b h => decide_eq_true (hCheck a b h))
    change loss P.first ≤ _ at h
    rw [hP] at h
    unfold loss at h
    dsimp only at h
    rw [hLen] at h
    exact h
  have h₁ : (∑ r, err T.first.code read₁ r) ≤ ε := (hErr C rfl read₁ hCheck₁).trans hLoss₁
  have h₂ : (∑ r, err T.second.code read₂ r) ≤ ε := (hErr T rfl read₂ hCheck₂).trans hLoss₂
  have hPoint (r : R) : bornWeight ((U - V) *ᵥ φ r) ≤
      8 * (err T.first.code read₁ r + err T.second.code read₂ r) := by
    let v := answerSign (read₁ (lab r)) • φ r
    have hu : bornWeight (U *ᵥ φ r - v) = 4 * err T.first.code read₁ r := B.responseSign_bit_branch_defect _ _ _ _
    have hv : bornWeight (V *ᵥ φ r - v) = 4 * err T.second.code read₂ r := B.responseSign_bit_branch_defect _ _ _ _
    have h := bornWeight_sub_le (U *ᵥ φ r - v) (V *ᵥ φ r - v)
    rw [sub_sub_sub_cancel_right, ← Matrix.sub_mulVec, hu, hv] at h
    linarith
  have hLocal : sourceQuestionError S κ L first prep T.first (U - V) ≤ 16 * ε := by
    have h := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hPoint r
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    change (∑ r, bornWeight ((U - V) *ᵥ φ r)) ≤ _
    linarith
  let u := B.nativeParityReflection T.first.code mask₁
  let v := B.nativeParityReflection T.second.code mask₂
  let pair : Bool → Question 9 := fun b => if b then T.first else q
  have hp (b : Bool) : (pair b).jointSize ≤ 3 := by cases b <;> assumption
  have hEq (p : Question 9) : encryptedDifferenceMass S κ L ℓ first prep u v (p.fixedCode ℓ) =
      sourceQuestionError S κ L first prep p (U - V) := by
    have hu (x : QState n) : runLayered u x = U *ᵥ x := B.nativeParityReflection_run _ _ _
    have hv (x : QState n) : runLayered v x = V *ᵥ x := B.nativeParityReflection_run _ _ _
    simp only [framedDifferenceMass_eq, hu, hv, ← Matrix.sub_mulVec, sourceQuestionError]
    rfl
  have h := hHide pair hp u v hSize
  change |encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep u v msg| ≤ 4 * η at h
  rw [hEq, hEq] at h
  change sourceQuestionError S κ L first prep q (U - V) ≤ _
  linarith [(abs_le.mp h).2]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNBasisOutcomeTensor


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

theorem basisBodyFit : 11 ≤ secondBodyWidth := by decide

private abbrev cvqcPrivate2_bodyFit := basisBodyFit

private def cvqcPrivate2_bodyPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb cvqcPrivate2_bodyFit
private def cvqcPrivate2_bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)

abbrev fixedBasisLayout : BasisLayout secondBodyWidth := secondLayout.basisLayout

private abbrev cvqcPrivate2_basisLayout := fixedBasisLayout

private theorem cvqcPrivate2_prefix_report_ne (j : Fin 11) (i : Fin 9) : cvqcPrivate2_bodyPrefix j ≠ cvqcPrivate2_basisLayout.report i := by
  intro h
  have hv := congrArg Fin.val h
  change j.val = 12 + i.val at hv
  have hj := j.isLt
  omega

private theorem cvqcPrivate2_bodyPrefix_data (i : Fin 9) :
    cvqcPrivate2_bodyPrefix (cvqcPrivate2_bankPrefix i) = cvqcPrivate2_basisLayout.data i := rfl

private theorem cvqcPrivate2_auxiliaryBasis_prefix (a : Qubits 11) (j : Fin 11) :
    auxiliaryBasis cvqcPrivate2_bodyFit a (cvqcPrivate2_bodyPrefix j) = a j :=
  Steane.replaceBits_inside cvqcPrivate2_bodyPrefix (fun _ => false) a j

private theorem cvqcPrivate2_auxiliaryBasis_high (a : Qubits 11) (j : Fin secondBodyWidth) (hj : 11 ≤ j.val) :
    auxiliaryBasis cvqcPrivate2_bodyFit a j = false := by
  apply Steane.replaceBits_outside
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  change i.val = j.val at hv
  have h := i.isLt
  omega

/-- The first eleven measured/output coordinates and the copied report
uniquely determine a surviving basis outcome. -/
def basisOutcome : Qubits 11 ↪ Qubits secondBodyWidth where
  toFun a := Steane.replaceBits cvqcPrivate2_basisLayout.report (auxiliaryBasis cvqcPrivate2_bodyFit a) (a ∘ cvqcPrivate2_bankPrefix)
  inj' a b hab := by
    funext i
    have he := congrFun hab (cvqcPrivate2_bodyPrefix i)
    change Steane.replaceBits cvqcPrivate2_basisLayout.report (auxiliaryBasis cvqcPrivate2_bodyFit a) (a ∘ cvqcPrivate2_bankPrefix) (cvqcPrivate2_bodyPrefix i) =
      Steane.replaceBits cvqcPrivate2_basisLayout.report (auxiliaryBasis cvqcPrivate2_bodyFit b) (b ∘ cvqcPrivate2_bankPrefix) (cvqcPrivate2_bodyPrefix i) at he
    have hOff : ¬∃ j, cvqcPrivate2_basisLayout.report j = cvqcPrivate2_bodyPrefix i := fun ⟨j, hj⟩ => cvqcPrivate2_prefix_report_ne i j hj.symm
    rw [Steane.replaceBits_outside _ _ _ _ hOff, Steane.replaceBits_outside _ _ _ _ hOff,
      cvqcPrivate2_auxiliaryBasis_prefix, cvqcPrivate2_auxiliaryBasis_prefix] at he
    exact he

theorem basisOutcome_prefix (a : Qubits 11) (j : Fin 11) : basisOutcome a (cvqcPrivate2_bodyPrefix j) = a j := by
  change Steane.replaceBits cvqcPrivate2_basisLayout.report (auxiliaryBasis cvqcPrivate2_bodyFit a) (a ∘ cvqcPrivate2_bankPrefix) (cvqcPrivate2_bodyPrefix j) = a j
  rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => cvqcPrivate2_prefix_report_ne j i hi.symm), cvqcPrivate2_auxiliaryBasis_prefix]

private theorem cvqcPrivate2_basisOutcome_slot (a : Qubits 11) (j : Fin 9) :
    basisOutcome a (cvqcPrivate2_basisLayout.report j) = a (cvqcPrivate2_bankPrefix j) :=
  Steane.replaceBits_inside cvqcPrivate2_basisLayout.report (auxiliaryBasis cvqcPrivate2_bodyFit a) (a ∘ cvqcPrivate2_bankPrefix) j

theorem basisOutcome_report (a : Qubits 11) : bodyReport (basisOutcome a) = List.ofFn (a ∘ cvqcPrivate2_bankPrefix) :=
  congrArg List.ofFn (funext (cvqcPrivate2_basisOutcome_slot a))

private theorem cvqcPrivate2_basisOutcome_reset (a : Qubits 11) :
    Steane.replaceBits cvqcPrivate2_basisLayout.report (basisOutcome a) (fun _ => false) = auxiliaryBasis cvqcPrivate2_bodyFit a := by
  funext j
  by_cases hj : ∃ d, cvqcPrivate2_basisLayout.report d = j
  · obtain ⟨d, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    exact (cvqcPrivate2_auxiliaryBasis_high a _ (by change 11 ≤ 12 + d.val; omega)).symm
  · rw [Steane.replaceBits_outside _ _ _ _ hj]
    exact Steane.replaceBits_outside _ _ _ _ hj

private theorem cvqcPrivate2_spectator_eq (a i : Qubits 11) :
    (∀ j, (¬∃ d, cvqcPrivate2_basisLayout.data d = j) → auxiliaryBasis cvqcPrivate2_bodyFit a j = auxiliaryBasis cvqcPrivate2_bodyFit i j) ↔
      ∀ j : Fin 2, a (Fin.natAdd 9 j) = i (Fin.natAdd 9 j) := by
  constructor
  · intro h j
    have hOff : ¬∃ d, cvqcPrivate2_basisLayout.data d = cvqcPrivate2_bodyPrefix (Fin.natAdd 9 j) := by
      rintro ⟨d, hd⟩
      have hv := congrArg Fin.val hd
      change d.val = 9 + j.val at hv
      have hd := d.isLt
      omega
    simpa only [cvqcPrivate2_auxiliaryBasis_prefix] using h _ hOff
  · intro h j hj
    by_cases hLow : j.val < 11
    · let s : Fin 11 := ⟨j.val, hLow⟩
      have hJ : cvqcPrivate2_bodyPrefix s = j := Fin.ext rfl
      have hS : 9 ≤ s.val := by
        by_contra hn
        have hD : s.val < 9 := by omega
        exact hj ⟨⟨s.val, hD⟩, (cvqcPrivate2_bodyPrefix_data _).symm.trans (Fin.ext rfl)⟩
      let tail : Fin 2 := ⟨s.val - 9, by omega⟩
      have hTail : Fin.natAdd 9 tail = s := Fin.ext (by
        change 9 + (s.val - 9) = s.val
        omega)
      rw [← hJ, cvqcPrivate2_auxiliaryBasis_prefix, cvqcPrivate2_auxiliaryBasis_prefix, ← hTail]
      exact h tail
    · have hHigh : 11 ≤ j.val := by omega
      rw [cvqcPrivate2_auxiliaryBasis_high a j hHigh, cvqcPrivate2_auxiliaryBasis_high i j hHigh]

/-- The two EPR auxiliaries are measured in no basis branch. Their local
operator is the identity, with the nine active rows in order. -/
def basisLocal (b : Basis 9) (j : Fin 11) : Matrix Bool Bool ℂ :=
  if h : j.val < 9 then bobLocalMeasurement (axes b ⟨j.val, h⟩) else 1

theorem basisLocal_bank (b : Basis 9) (j : Fin 9) :
    basisLocal b (cvqcPrivate2_bankPrefix j) = bobLocalMeasurement (axes b j) :=
  dif_pos j.isLt

theorem basisLocal_tail (b : Basis 9) (j : Fin 2) : basisLocal b (Fin.natAdd 9 j) = 1 :=
  dif_neg (by change ¬9 + j.val < 9; omega)

private theorem cvqcPrivate2_product_identity_two (a i : Qubits 11) (p : ℂ) :
    p * (∏ j : Fin 2, (1 : Matrix Bool Bool ℂ) (a (Fin.natAdd 9 j)) (i (Fin.natAdd 9 j))) =
      if ∀ j : Fin 2, a (Fin.natAdd 9 j) = i (Fin.natAdd 9 j) then p else 0 := by
  by_cases h : ∀ j : Fin 2, a (Fin.natAdd 9 j) = i (Fin.natAdd 9 j)
  · rw [if_pos h]
    simp [Matrix.one_apply, h]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hz : (∏ j : Fin 2, (1 : Matrix Bool Bool ℂ) (a (Fin.natAdd 9 j)) (i (Fin.natAdd 9 j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
    rw [hz, mul_zero]

/-- Exact nine-site native measurement amplitudes as a product on eleven
active coordinates with the original two spectator bits. -/
theorem basisSeed_tensor (b : Basis 9) (a i : Qubits 11) :
    nativeSeedMatrix cvqcPrivate2_bodyFit (basisCircuit cvqcPrivate2_basisLayout b) (basisOutcome a) i =
      ∏ j : Fin 11, basisLocal b j (a j) (i j) := by
  rw [basisCircuit_seed_entry cvqcPrivate2_bodyFit cvqcPrivate2_basisLayout b (by intro j; change 11 ≤ 12 + j.val; omega)]
  have hCopy : basisOutcome a ∘ cvqcPrivate2_basisLayout.report = basisOutcome a ∘ cvqcPrivate2_basisLayout.data := by
    funext j
    rw [Function.comp_apply, Function.comp_apply, cvqcPrivate2_basisOutcome_slot, ← cvqcPrivate2_bodyPrefix_data, basisOutcome_prefix]
  rw [cvqcPrivate2_basisOutcome_reset]
  have hRight : (∏ j : Fin 11, basisLocal b j (a j) (i j)) =
      (∏ j : Fin 9, bobLocalMeasurement (axes b j) (a (cvqcPrivate2_bankPrefix j)) (i (cvqcPrivate2_bankPrefix j))) *
        ∏ j : Fin 2, (1 : Matrix Bool Bool ℂ) (a (Fin.natAdd 9 j)) (i (Fin.natAdd 9 j)) := by
    rw [Fin.prod_univ_add (a := 9) (b := 2) (fun j : Fin 11 => basisLocal b j (a j) (i j))]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j _ => congrFun (congrFun (basisLocal_bank b j) _) _)
      (Finset.prod_congr rfl fun j _ => congrFun (congrFun (basisLocal_tail b j) _) _)
  rw [hRight, cvqcPrivate2_product_identity_two]
  apply if_congr ((and_iff_right hCopy).trans (cvqcPrivate2_spectator_eq _ _)) _ rfl
  apply Finset.prod_congr rfl
  intro j _
  rw [← cvqcPrivate2_bodyPrefix_data, basisOutcome_prefix, cvqcPrivate2_auxiliaryBasis_prefix]

/-- Outputs outside the copied-report basis have zero amplitude in the
actual measurement circuit. -/
theorem basisSeed_outside (b : Basis 9) (x : Qubits secondBodyWidth) (i : Qubits 11)
    (hx : x ∉ Set.range basisOutcome) :
    nativeSeedMatrix cvqcPrivate2_bodyFit (basisCircuit cvqcPrivate2_basisLayout b) x i = 0 := by
  rw [basisCircuit_seed_entry cvqcPrivate2_bodyFit cvqcPrivate2_basisLayout b (by intro j; change 11 ≤ 12 + j.val; omega)]
  apply if_neg
  rintro ⟨hCopy, hSpec⟩
  let a := x ∘ cvqcPrivate2_bodyPrefix
  apply hx
  refine ⟨a, ?_⟩
  funext j
  by_cases hReport : ∃ d, cvqcPrivate2_basisLayout.report d = j
  · obtain ⟨d, rfl⟩ := hReport
    rw [cvqcPrivate2_basisOutcome_slot]
    exact (congrFun hCopy d).symm
  · change Steane.replaceBits cvqcPrivate2_basisLayout.report (auxiliaryBasis cvqcPrivate2_bodyFit a) (a ∘ cvqcPrivate2_bankPrefix) j = x j
    rw [Steane.replaceBits_outside _ _ _ _ hReport]
    by_cases hj : j.val < 11
    · let s : Fin 11 := ⟨j.val, hj⟩
      have hs : cvqcPrivate2_bodyPrefix s = j := Fin.ext rfl
      rw [← hs, cvqcPrivate2_auxiliaryBasis_prefix]
      rfl
    · have hHigh : 11 ≤ j.val := by omega
      rw [cvqcPrivate2_auxiliaryBasis_high a j hHigh]
      have hOff : ¬∃ d, cvqcPrivate2_basisLayout.data d = j := by
        rintro ⟨d, hd⟩
        have hv := congrArg Fin.val hd
        change d.val = j.val at hv
        have hD := d.isLt
        omega
      have h := hSpec j hOff
      rwa [Steane.replaceBits_outside _ _ _ _ hReport, cvqcPrivate2_auxiliaryBasis_high i j hHigh, eq_comm] at h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNControlXSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem firstMarginal_reportBit_check {n : ℕ} (T : Trial n) (hBits : T.first.answerBits = 1)
    (a b : Str) (h : (wrapConsistency T true false).acceptsReport a b = true) :
    reportBit b = reportBit a := by
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  have he : b.take T.first.answerBits = a.take T.first.answerBits := (beq_iff_eq.mp h.2).symm
  have hf := congrArg reportBit he
  unfold reportBit at hf ⊢
  rwa [hBits, reportPrefix_getD a 0 1 (by decide), reportPrefix_getD b 0 1 (by decide)] at hf

theorem firstMarginal_reportBit_loss {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (T : Trial 9)
    (hBits : T.first.answerBits = 1) (hFit : T.first.jointSize ≤ 3) :
    let ℓ := Question.frameWidth 9
    let q := T.first.fixedCode ℓ
    let ψ := runLayered prep (zeroState n)
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - B.responseEffect T.first.code
        (fun z => decide (reportBit z = reportBit (decodedLabel S κ L ℓ r q decode)))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first q ψ r)) ≤
      bornWeight ψ - ((wrapConsistency T true false).questionSet ℓ decode).testScore S κ L first B ψ := by
  let ℓ := Question.frameWidth 9
  let C := wrapConsistency T true false
  let ψ := runLayered prep (zeroState n)
  have h := fixedTrial_mismatch_defect_le C S κ L ℓ first B ψ decode
    (fun a b => decide (reportBit b = reportBit a))
    (fun a b h => decide_eq_true (firstMarginal_reportBit_check T hBits a b h))
  dsimp only [fixedFirstState] at h
  rw [sourceQuestion_frame_length C.first hFit] at h
  exact h

private def cvqcPrivate3_jointParityMask {w : ℕ} (h : 1 < w) (j : Fin 3) : List (Fin w) :=
  let i₀ : Fin w := ⟨0, by omega⟩
  let i₁ : Fin w := ⟨1, h⟩
  if j = 0 then [i₀] else if j = 1 then [i₁] else [i₀, i₁]

private theorem cvqcPrivate3_jointParityMask_length {w : ℕ} (h : 1 < w) (j : Fin 3) :
    (cvqcPrivate3_jointParityMask h j).length ≤ 2 := by
  unfold cvqcPrivate3_jointParityMask
  split
  · simp
  · split <;> simp

private theorem cvqcPrivate3_jointParityMask_read {w : ℕ} (h : 1 < w) (j : Fin 3) (s : Str) :
    parityReport ((cvqcPrivate3_jointParityMask h j).map Fin.val) s =
      if j = 0 then s.getD 0 false else if j = 1 then s.getD 1 false else
        xor (s.getD 0 false) (s.getD 1 false) := by
  fin_cases j <;> simp [cvqcPrivate3_jointParityMask, parityReport]

private theorem cvqcPrivate3_productX_report_check {w : ℕ} (h : 1 < w) (r : ParityLabel 9) (j : Fin 3) (a b : Str)
    (hAccept : (productXCharacterization r j).acceptsReport a b = true) :
    parityReport ((cvqcPrivate3_jointParityMask h j).map Fin.val) b = reportBit a := by
  unfold Trial.acceptsReport at hAccept
  rw [Trial.accepts, Bool.and_eq_true] at hAccept
  have he : (a.take 1).getD 0 false =
      if j = 0 then (b.take 2).getD 0 false else if j = 1 then (b.take 2).getD 1 false else
        xor ((b.take 2).getD 0 false) ((b.take 2).getD 1 false) := beq_iff_eq.mp hAccept.2
  rw [reportPrefix_getD a 0 1 (by decide), reportPrefix_getD b 0 2 (by decide),
    reportPrefix_getD b 1 2 (by decide)] at he
  rw [cvqcPrivate3_jointParityMask_read]
  exact he.symm

/-- The three literal X-control comparisons certify the product of the
prover's R and control-X observables on every framed first question. -/
theorem productX_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (r : ParityLabel 9)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (hLoss : ∀ (j : Fin 3) (c : Bool), let T := wrapConsistency (productXCharacterization r j) c false
      let ψ := runLayered prep (zeroState n)
      bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η) :
    let A := smallAnswerMatrix B (.small (.small (.parity r)))
    let Xc := smallAnswerMatrix B (.small (.small .auxiliaryX))
    let AX := smallAnswerMatrix B (.small (.small (.productX r)))
    sourceQuestionError S κ L first prep q (AX - A * Xc) ≤ 384 * ε + 112 * η := by
  let T := productXCharacterization r
  let E := sourceQuestionError S κ L first prep q
  let ℓ := Question.frameWidth 9
  have hPos : 0 < B.outW.length := by omega
  have hTwo : 1 < B.outW.length := by omega
  let mask₁ : List (Fin B.outW.length) := [⟨0, hPos⟩]
  let mask₂ := cvqcPrivate3_jointParityMask hTwo
  let U (j : Fin 3) := smallAnswerMatrix B (T j).first
  let V (j : Fin 3) := B.responseSign (T j).second.code (parityReport ((mask₂ j).map Fin.val))
  have hUsize (j : Fin 3) : numInstr (B.nativeParityReflection (T j).first.code mask₁) ≤
      8 * (n + numInstr B.circ) + 2 := smallAnswerWord_numInstr_le _ _ _
  have hVsize (j : Fin 3) : numInstr (B.nativeParityReflection (T j).second.code (mask₂ j)) ≤
      8 * (n + numInstr B.circ) + 4 := by
    have hLen := cvqcPrivate3_jointParityMask_length hTwo j
    have h := B.nativeParityReflection_numInstr_le (T j).second.code (mask₂ j)
    change (mask₂ j).length ≤ 2 at hLen
    omega
  have hCross (j : Fin 3) : E (U j - V j) ≤ 16 * ε + 4 * η := by
    have hBudget : numInstr (B.nativeParityReflection (T j).first.code mask₁) +
        numInstr (B.nativeParityReflection (T j).second.code (mask₂ j)) ≤ largeParityGateBudget B := by
      have h₁ := hUsize j
      have h₂ := hVsize j
      unfold largeParityGateBudget magicSquareGateBudget
      omega
    have h := sourceCrossConsistency_of_hiding S κ L first B prep decode (T j) ε η (largeParityGateBudget B)
      q hFit (by change 0 ≤ 3; decide) mask₁ (mask₂ j)
      (by rw [parityReport_head]; exact firstMarginal_reportBit_check (T j) rfl)
      (by rw [parityReport_head]; exact cvqcPrivate3_productX_report_check hTwo r j)
      (hLoss j true) (hLoss j false) hBudget hHide
    rw [parityReport_head] at h
    exact h
  have hPair : V 0 * V 1 = V 2 := by
    change B.responseSign (T 0).second.code (parityReport ((cvqcPrivate3_jointParityMask hTwo 0).map Fin.val)) *
      B.responseSign (T 0).second.code (parityReport ((cvqcPrivate3_jointParityMask hTwo 1).map Fin.val)) =
      B.responseSign (T 0).second.code (parityReport ((cvqcPrivate3_jointParityMask hTwo 2).map Fin.val))
    rw [B.responseSign_mul_xor]
    congr 1
    funext z
    rw [cvqcPrivate3_jointParityMask_read, cvqcPrivate3_jointParityMask_read, cvqcPrivate3_jointParityMask_read]
    rfl
  let d := U 0 - V 0
  let u := B.nativeParityReflection (T 0).first.code mask₁
  let v := B.nativeParityReflection (T 0).second.code (mask₂ 0)
  let w := B.nativeParityReflection (T 1).first.code mask₁
  let read (rec : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    reportBit (decodedLabel S κ L ℓ rec ((T 1).first.fixedCode ℓ) decode)
  have hd (z : QState n) : runLayered u z - runLayered v z = d *ᵥ z := by
    simp only [u, v, d, B.nativeParityReflection_run, Matrix.sub_mulVec]
    rw [parityReport_head]
    rfl
  have hSize : numInstr u + numInstr v + 2 * numInstr w ≤ largeParityGateBudget B := by
    have h₀ : numInstr u ≤ 8 * (n + numInstr B.circ) + 2 := hUsize 0
    have h₁ : numInstr v ≤ 8 * (n + numInstr B.circ) + 4 := hVsize 0
    have h₂ : numInstr w ≤ 8 * (n + numInstr B.circ) + 2 := hUsize 1
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  have hFirst : (T 1).first.jointSize ≤ 3 := by change 0 ≤ 3; decide
  have hm := (firstMarginal_reportBit_loss S κ L first B prep decode (T 1) rfl hFirst).trans (hLoss 1 true)
  have hs := sourceQuestionError_native_switching S κ L first B prep u v d hd q (T 1).first hFit
    hFirst (T 1).first.code mask₁ (largeParityGateBudget B) ε η read
    (by rw [parityReport_head]; exact hm) hSize hHide
  rw [parityReport_head] at hs
  change E (d * U 1) ≤ 2 * E d + 32 * ε + 12 * η at hs
  have hInsert : E (d * U 1) ≤ 64 * ε + 20 * η := by linarith [hCross 0]
  have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
  have hLeft : E (V 0 * (V 1 - U 1)) = E (V 1 - U 1) := by
    apply sourceQuestionError_left_iso
    unfold V
    rw [B.responseSign_hermitian, B.responseSign_square]
  let e₀ := U 2 - V 2
  let e₁ := (V 0 - U 0) * U 1
  let e₂ := V 0 * (V 1 - U 1)
  have he₁ : E e₁ ≤ 64 * ε + 20 * η := by
    change E ((V 0 - U 0) * U 1) ≤ _
    rw [← neg_sub (U 0) (V 0), Matrix.neg_mul, hNeg]
    exact hInsert
  have he₂ : E e₂ ≤ 16 * ε + 4 * η := by
    change E (V 0 * (V 1 - U 1)) ≤ _
    rw [hLeft, ← neg_sub (U 1) (V 1), hNeg]
    exact hCross 1
  have hEq : U 2 - U 0 * U 1 = e₀ + e₁ + e₂ := by
    simp only [e₀, e₁, e₂, Matrix.sub_mul, Matrix.mul_sub, hPair]
    abel
  have h₀ := sourceQuestionError_add_le S κ L first prep q e₀ e₁
  have h₁ := sourceQuestionError_add_le S κ L first prep q (e₀ + e₁) e₂
  change E (e₀ + e₁) ≤ 2 * E e₀ + 2 * E e₁ at h₀
  change E (e₀ + e₁ + e₂) ≤ 2 * E (e₀ + e₁) + 2 * E e₂ at h₁
  have hNonneg : 0 ≤ E e₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he₀ : E e₀ ≤ 16 * ε + 4 * η := hCross 2
  change E (U 2 - U 0 * U 1) ≤ _
  rw [hEq]
  linarith

theorem productX_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) :
    let r := (sourceConjugationLabels relation a b).2.2
    let A := smallAnswerMatrix B (.small (.small (.parity r)))
    let Xc := smallAnswerMatrix B (.small (.small .auxiliaryX))
    let AX := smallAnswerMatrix B (.small (.small (.productX r)))
    sourceQuestionError S κ L first prep q (AX - A * Xc) ≤ 384 * sourceLocalLoss bits ε η + 112 * η := by
  let p := sourceConjugationLabels relation a b
  apply productX_error_of_hiding S κ L first B prep decode (sourceLocalLoss bits ε η) η p.2.2 hOut q hFit _ hHide
  intro j mode
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  let cs : CommutationCoins := ⟨false, 0, 0, false, false, false⟩
  let coin : ConjugationCoins := ⟨2, 0, cs, 0, false, j, mode, false⟩
  obtain ⟨c, hc, he⟩ := sourceTrial_conjugationLeaf (sampleSourceCoins 0 (fun i => i.elim0)) relation a b coin
  exact ⟨c, by rw [hc]; decide, by simpa [conjugation, coin, p] using he⟩

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNBasisEPRProduct


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate4_tag_effects_sum (w : Axis) :
    sourceTagState (w, false) + sourceTagState (w, true) = 1 := by
  rw [sourceTagState_formula, sourceTagState_formula]
  ext i j
  simp only [Bool.false_eq_true, if_false, if_true, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem bobLocalMeasurement_unitary (w : Axis) :
    (bobLocalMeasurement w)ᴴ * bobLocalMeasurement w = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]
  have h := congrFun (congrFun (cvqcPrivate4_tag_effects_sum w) i) j
  rw [← bobLocalMeasurement_dyad w false, ← bobLocalMeasurement_dyad w true] at h
  simpa only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, add_comm] using h

theorem basisLocal_unitary (b : Basis 9) (j : Fin 11) :
    (basisLocal b j)ᴴ * basisLocal b j = 1 := by
  by_cases hj : j.val < 9
  · rw [basisLocal, dif_pos hj]
    exact bobLocalMeasurement_unitary _
  · simp [basisLocal, hj]

/-- The local Born factor on one of the original shared EPR pairs. -/
def matrixEPRWeight (U V : Matrix Bool Bool ℂ) (a b : Bool) : ℝ :=
  (1 / 2 : ℝ) * ‖(V * Uᴴ) b a‖ ^ 2

theorem matrixEPRWeight_normalized (U V : Matrix Bool Bool ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ∑ p : Bool × Bool, matrixEPRWeight U V p.1 p.2 = 1 := by
  have h := eprOutput_born (1 : ℂ) U V
  rw [hV, hU, Matrix.one_mul] at h
  have hTrace : ((1 : Matrix Bool Bool ℂ).trace).re = 2 := by simp [Matrix.trace_one, Fintype.card_bool]
  simp only [eprOutput, one_smul, norm_one, one_pow, one_mul, hTrace] at h
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [matrixEPRWeight, ← Finset.mul_sum, h]
  norm_num

private theorem cvqcPrivate4_rows_gram_single (U : Matrix Bool Bool ℂ) (a : Bool) :
    (reportRows U (fun b => b == a))ᴴ * reportRows U (fun b => b == a) =
      Matrix.vecMulVec (star (U a)) (U a) := by
  ext i j
  cases a <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, reportRows, Matrix.vecMulVec_apply]

theorem matrixEPRWeight_axes (w z : Axis) (a b : Bool) :
    matrixEPRWeight (bobLocalMeasurement w) (bobLocalMeasurement z) a b = localEPRWeight w z a b := by
  let U := bobLocalMeasurement w
  let V := bobLocalMeasurement z
  have h := eprReport_born (1 : ℂ) U V (fun t => t == a) (fun t => t == b)
  have hSum : (∑ y : Bool, ∑ x : Bool, if (x == a) && (y == b) then
      ‖eprOutput (1 : ℂ) U V y x‖ ^ 2 else 0) = ‖(V * Uᴴ) b a‖ ^ 2 := by
    cases a <;> cases b <;> simp [eprOutput]
  rw [hSum, cvqcPrivate4_rows_gram_single, cvqcPrivate4_rows_gram_single] at h
  change ‖(V * Uᴴ) b a‖ ^ 2 = ‖(1 : ℂ)‖ ^ 2 *
    ((Matrix.vecMulVec (star (bobLocalMeasurement z b)) (bobLocalMeasurement z b) *
      Matrix.vecMulVec (star (bobLocalMeasurement w a)) (bobLocalMeasurement w a)).trace).re at h
  rw [bobLocalMeasurement_dyad, bobLocalMeasurement_dyad, Matrix.trace_mul_comm] at h
  simp only [norm_one, one_pow, one_mul] at h
  exact congrArg ((1 / 2 : ℝ) * ·) h

theorem eprScale11_norm :
    ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11)‖ ^ 2 = (1 / 2 : ℝ) ^ 11 := by
  have h : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg h, ← pow_mul, Nat.mul_comm, pow_mul]
  have hInv : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [hInv]

/-- The complete two-sided native basis circuit has eleven independent local
Born factors. The two unmeasured auxiliary pairs are included explicitly. -/
theorem basisPair_weight (u v : Basis 9) (a b : Qubits 11) :
    let h : 11 ≤ secondBodyWidth := basisBodyFit
    let U := nativeSeedMatrix h (basisCircuit fixedBasisLayout u)
    let V := nativeSeedMatrix h (basisCircuit fixedBasisLayout v)
    ‖eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11) U V (basisOutcome b) (basisOutcome a)‖ ^ 2 =
      ∏ j : Fin 11, matrixEPRWeight (basisLocal u j) (basisLocal v j) (a j) (b j) := by
  dsimp only
  rw [eprOutput_apply]
  have hSum :
      (∑ i : Qubits 11,
        nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout v) (basisOutcome b) i *
          star (nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout u) (basisOutcome a) i)) =
      ∏ j : Fin 11, (basisLocal v j * (basisLocal u j)ᴴ) (b j) (a j) := by
    simp_rw [basisSeed_tensor]
    simp only [star_prod, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← Finset.prod_mul_distrib, Fintype.prod_sum]
  rw [hSum, norm_mul, mul_pow, eprScale11_norm, norm_prod, ← Finset.prod_pow]
  simp only [matrixEPRWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem cvqcPrivate4_basisPair_vanish_left (u v : Basis 9) (a b : Qubits secondBodyWidth)
    (ha : a ∉ Set.range basisOutcome) :
    let h : 11 ≤ secondBodyWidth := basisBodyFit
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11)
      (nativeSeedMatrix h (basisCircuit fixedBasisLayout u))
      (nativeSeedMatrix h (basisCircuit fixedBasisLayout v)) b a = 0 := by
  dsimp only
  rw [eprOutput_apply]
  simp_rw [basisSeed_outside u a _ ha]
  simp

private theorem cvqcPrivate4_basisPair_vanish_right (u v : Basis 9) (a b : Qubits secondBodyWidth)
    (hb : b ∉ Set.range basisOutcome) :
    let h : 11 ≤ secondBodyWidth := basisBodyFit
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11)
      (nativeSeedMatrix h (basisCircuit fixedBasisLayout u))
      (nativeSeedMatrix h (basisCircuit fixedBasisLayout v)) b a = 0 := by
  dsimp only
  rw [eprOutput_apply]
  simp_rw [basisSeed_outside v b _ hb]
  simp

/-- Reduce any full-report predicate on two basis questions to the eleven
local product factors and the surviving ordered report strings. -/
theorem basisPair_born (u v : Basis 9) (check : Str → Str → Bool) :
    let h : 11 ≤ secondBodyWidth := basisBodyFit
    let U := nativeSeedMatrix h (basisCircuit fixedBasisLayout u)
    let V := nativeSeedMatrix h (basisCircuit fixedBasisLayout v)
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
    (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
      if check (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) =
    ∑ a : Qubits 11, ∑ b : Qubits 11,
      if check (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) then
        ∏ j : Fin 11, matrixEPRWeight (basisLocal u j) (basisLocal v j) (a j) (b j)
      else 0 := by
  dsimp only
  let h : 11 ≤ secondBodyWidth := basisBodyFit
  let U := nativeSeedMatrix h (basisCircuit fixedBasisLayout u)
  let V := nativeSeedMatrix h (basisCircuit fixedBasisLayout v)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  let f (x y : Qubits secondBodyWidth) : ℝ :=
    if check (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0
  let image := Finset.univ.map basisOutcome
  have hOutside (a : Qubits secondBodyWidth) (ha : a ∉ image) : a ∉ Set.range basisOutcome := by
    rintro ⟨b, rfl⟩
    exact ha (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)
  have hX : (∑ x ∈ image, ∑ y, f x y) = ∑ x, ∑ y, f x y := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    unfold f
    rw [cvqcPrivate4_basisPair_vanish_left u v x y (hOutside x hx)]
    split <;> simp
  have hY (x : Qubits secondBodyWidth) : (∑ y ∈ image, f x y) = ∑ y, f x y := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro y _ hy
    unfold f
    rw [cvqcPrivate4_basisPair_vanish_right u v x y (hOutside y hy)]
    split <;> simp
  change (∑ x, ∑ y, f x y) = _
  rw [← hX, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hY, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold f
  rw [basisPair_weight u v a b]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNControlZTrials


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable abbrev conjugateTrialLoss {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (p q : ParityLabel 9) (j : Fin 4) (b wrap : Bool) : ℝ :=
  let ψ := runLayered prep (zeroState n)
  let T := wrapConsistency (conjugateCharacterization p q j b) wrap false
  bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ

theorem conjugateTrialLoss_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (relation : Fin 3) (a b : Qubits 9) (j : Fin 4) (takeB wrap : Bool) :
    let p := sourceConjugationLabels relation a b
    conjugateTrialLoss S κ L first B prep decode p.1 p.2.1 j takeB wrap ≤ sourceLocalLoss bits ε η := by
  let p := sourceConjugationLabels relation a b
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  let cs : CommutationCoins := ⟨false, 0, 0, false, false, false⟩
  let coin : ConjugationCoins := ⟨1, 0, cs, j, takeB, 0, wrap, false⟩
  obtain ⟨c, hc, he⟩ := sourceTrial_conjugationLeaf (sampleSourceCoins 0 (fun i => i.elim0)) relation a b coin
  exact ⟨c, by rw [hc]; decide, by simpa [conjugation, coin, p] using he⟩

theorem parityReport_single {w : ℕ} (j : Fin w) :
    parityReport (([j] : List (Fin w)).map Fin.val) = fun s => s.getD j.val false := by
  funext s
  simp [parityReport]

def conjugateMarginalSlot (takeB control : Bool) : Fin 4 :=
  if control then 3 else if takeB then 1 else 0

private theorem cvqcPrivate5_conjugateMarginal_check (p q : ParityLabel 9) (takeB control : Bool) (lab raw : Str)
    (h : (conjugateCharacterization p q (conjugateMarginalSlot takeB control) takeB).acceptsReport lab raw = true) :
    raw.getD control.toNat false = reportBit lab := by
  unfold Trial.acceptsReport at h
  rw [Trial.accepts, Bool.and_eq_true] at h
  have hRead : (lab.take 1).getD 0 false = (raw.take 2).getD control.toNat false := by
    cases takeB <;> cases control <;> exact beq_iff_eq.mp h.2
  rw [reportPrefix_getD lab 0 1 (by decide), reportPrefix_getD raw control.toNat 2 (by cases control <;> decide)] at hRead
  exact hRead.symm

/-- The A/Z or B/Z joint report has the same two marginal observables as the
two corresponding one-bit questions, in the source defect uniformly over
the hidden first question. -/
theorem conjugateMarginal_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (p r : ParityLabel 9)
    (takeB control : Bool) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (hLoss : ∀ wrap, conjugateTrialLoss S κ L first B prep decode p r (conjugateMarginalSlot takeB control) takeB wrap ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η) :
    let T := conjugateCharacterization p r (conjugateMarginalSlot takeB control) takeB
    let U := smallAnswerMatrix B T.first
    let V := B.responseSign T.second.code (fun s => s.getD control.toNat false)
    sourceQuestionError S κ L first prep q (U - V) ≤ 16 * ε + 4 * η := by
  let T := conjugateCharacterization p r (conjugateMarginalSlot takeB control) takeB
  let m₁ : List (Fin B.outW.length) := [⟨0, by omega⟩]
  let m₂ : List (Fin B.outW.length) := [⟨control.toNat, by cases control <;> simp_all <;> omega⟩]
  have hBits : T.first.answerBits = 1 := rfl
  have hSize : numInstr (B.nativeParityReflection T.first.code m₁) +
      numInstr (B.nativeParityReflection T.second.code m₂) ≤ largeParityGateBudget B := by
    have h₁ := B.nativeParityReflection_numInstr_le T.first.code m₁
    have h₂ := B.nativeParityReflection_numInstr_le T.second.code m₂
    have hLen₁ : m₁.length = 1 := rfl
    have hLen₂ : m₂.length = 1 := rfl
    rw [hLen₁] at h₁
    rw [hLen₂] at h₂
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  have hRead₁ : parityReport (m₁.map Fin.val) = reportBit := parityReport_head _
  have hRead₂ : parityReport (m₂.map Fin.val) = fun s => s.getD control.toNat false := parityReport_single _
  have h := sourceCrossConsistency_of_hiding S κ L first B prep decode T ε η (largeParityGateBudget B) q hFit
    (by change 0 ≤ 3; decide) m₁ m₂
    (by rw [hRead₁]; exact firstMarginal_reportBit_check T hBits)
    (by rw [hRead₁, hRead₂]; exact cvqcPrivate5_conjugateMarginal_check p r takeB control)
    (hLoss true) (hLoss false) hSize hHide
  rw [hRead₁, hRead₂] at h
  exact h

def conjugateConditionAgrees (takeB : Bool) (lab raw : Str) : Bool :=
  (takeB != raw.getD 1 false) || (reportBit lab == reportBit raw)

private theorem cvqcPrivate5_conjugateCondition_check (p r : ParityLabel 9) (takeB : Bool) (lab raw : Str)
    (h : (conjugateCharacterization p r 2 takeB).acceptsReport lab raw = true) :
    conjugateConditionAgrees takeB lab raw = true := by
  unfold Trial.acceptsReport at h
  rw [Trial.accepts, Bool.and_eq_true] at h
  have he : ((takeB != (raw.take 2).getD 1 false) ||
      ((lab.take 1).getD 0 false == (raw.take 2).getD 0 false)) = true := h.2
  rw [reportPrefix_getD raw 1 2 (by decide), reportPrefix_getD raw 0 2 (by decide),
    reportPrefix_getD lab 0 1 (by decide)] at he
  exact he

/-- The actual conditioned verifier comparison bounds the wrong joint
cell mass on the encrypted conjugation question. -/
theorem conjugateCondition_mismatch_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (p r : ParityLabel 9) (takeB : Bool) :
    let ℓ := Question.frameWidth 9
    let T := conjugateCharacterization p r 2 takeB
    let q := T.first.fixedCode ℓ
    let ψ := runLayered prep (zeroState n)
    (∑ rec : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - B.responseEffect T.second.code (conjugateConditionAgrees takeB
        (decodedLabel S κ L ℓ rec q decode))) *ᵥ compiledCHSHFirstState S κ L ℓ first q ψ rec)) ≤
        conjugateTrialLoss S κ L first B prep decode p r 2 takeB false := by
  let ℓ := Question.frameWidth 9
  let T := conjugateCharacterization p r 2 takeB
  have h := fixedTrial_mismatch_defect_le T S κ L ℓ first B (runLayered prep (zeroState n)) decode
    (conjugateConditionAgrees takeB) (cvqcPrivate5_conjugateCondition_check p r takeB)
  dsimp only [fixedFirstState] at h
  rw [sourceQuestion_frame_length T.first (by change 0 ≤ 3; decide)] at h
  exact h

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceCombinationHiding


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def SourceCombinationHiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (k gateCap : ℕ) (η : ℝ) : Prop :=
  let ℓ := Question.frameWidth 9
  ∀ (q : Bool → Question 9), (∀ b, (q b).jointSize ≤ 3) → ∀ words : Qubits k → Layered n,
    (∀ j, numInstr (words j) ≤ gateCap) →
    |encryptedCombinationMass S κ L ℓ first prep words ((q false).fixedCode ℓ) -
      encryptedCombinationMass S κ L ℓ first prep words ((q true).fixedCode ℓ)| ≤ ((2 : ℝ) ^ k)^2 * η

theorem SourceCombinationHiding.mono {n k : ℕ} {S : QFHEScheme} {κ L : ℕ} {first : RoundStep n}
    {prep : Layered n} {a b : ℕ} {η : ℝ} (h : SourceCombinationHiding S κ L first prep k b η)
    (hle : a ≤ b) : SourceCombinationHiding S κ L first prep k a η :=
  fun q hFit words hSize => h q hFit words (fun j => (hSize j).trans hle)

theorem nativeSourceCombination_hiding {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L : ℕ) (first : RoundStep n)
        (prep : Layered n) (k gateCap : ℕ) (σ η : ℝ),
        let ℓ := Question.frameWidth 9
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (forgottenCombinationPacketSizeBound first k K C (2 * ℓ + 1) (numInstr prep) gateCap : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        SourceCombinationHiding S κ L first prep k gateCap η := by
  obtain ⟨keyCap, cipherCap, hCap⟩ := sourcePacketLengths_polynomial hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L first prep k gateCap σ η
  dsimp only [SourceCombinationHiding]
  intro hBudget hSecure q hFit words hWord
  let ℓ := Question.frameWidth 9
  let K := keyCap.eval (κ + L)
  let C := cipherCap.eval (κ + L)
  let m (b : Bool) := (q b).fixedCode ℓ
  have hLen (b : Bool) : (m b).length = ℓ := sourceQuestion_frame_length (q b) (hFit b)
  have hReply : (true :: m false ++ m true).length ≤ 2 * ℓ + 1 := by
    simp only [List.length_cons, List.length_append, hLen]
    omega
  have hSize := forgottenCombinationPacketTest_size_le first prep words K C
    (true :: m false ++ m true) (2 * ℓ + 1) gateCap hReply hWord
  have hSizeR : (((forgottenCombinationPacketTest first prep words).cpaProver K C
      (true :: m false ++ m true)).size : ℝ) ≤
      (forgottenCombinationPacketSizeBound first k K C (2 * ℓ + 1) (numInstr prep) gateCap : ℝ) := by
    exact_mod_cast hSize
  exact encryptedCombinationMass_hiding S κ L ℓ K C first prep words m hLen
    (fun b g e => hCap κ L g e (m b) (hLen b)) σ η (hSizeR.trans hBudget) hSecure

/-- A circuit sum can be used as a matrix defect directly in the source
question comparison, preserving its original physical report weights. -/
theorem sourceError_combination_hiding {n k : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (words : Qubits k → Layered n) (gateCap : ℕ)
    (D : Matrix (Qubits n) (Qubits n) ℂ) (hD : ∀ ψ, (∑ i, runLayered (words i) ψ) = D *ᵥ ψ)
    (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3) (η : ℝ)
    (hSize : ∀ j, numInstr (words j) ≤ gateCap)
    (hHide : SourceCombinationHiding S κ L first prep k gateCap η) :
    |sourceQuestionError S κ L first prep (q false) D - sourceQuestionError S κ L first prep (q true) D| ≤
      ((2 : ℝ) ^ k)^2 * η := by
  have h := hHide q hFit words hSize
  rw [framedCombinationMass_eq, framedCombinationMass_eq] at h
  simpa only [sourceQuestionError, hD] using h

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNBellOverlapSupport


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate7_pair_sum_zero {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (f : Qubits n → ℂ)
    (h : ∀ x : Qubits n, ∑ z : Bool × Bool,
      f (Function.update (Function.update x p z.1) q z.2) = 0) :
    ∑ x, f x = 0 := by
  let Rest := { j : Fin n // j ≠ p ∧ j ≠ q } → Bool
  let base (r : Rest) : Qubits n := fun j => if hj : j ≠ p ∧ j ≠ q then r ⟨j, hj⟩ else false
  let e : Qubits n ≃ Rest × (Bool × Bool) :=
    { toFun := fun x => (fun j => x j, (x p, x q))
      invFun := fun r => Function.update (Function.update (base r.1) p r.2.1) q r.2.2
      left_inv := by
        intro x
        funext j
        by_cases hjp : j = p
        · subst j
          exact (Function.update_of_ne hpq _ _).trans (Function.update_self ..)
        · by_cases hjq : j = q
          · subst j
            exact Function.update_self ..
          · dsimp only
            rw [Function.update_of_ne hjq, Function.update_of_ne hjp]
            exact dif_pos ⟨hjp, hjq⟩
      right_inv := by
        rintro ⟨r, a, b⟩
        apply Prod.ext
        · funext j
          dsimp only
          rw [Function.update_of_ne j.property.2, Function.update_of_ne j.property.1]
          exact dif_pos j.property
        · apply Prod.ext
          · exact (Function.update_of_ne hpq _ _).trans (Function.update_self ..)
          · exact Function.update_self .. }
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro r _
  exact h (base r)

private abbrev cvqcPrivate7_prefix11 : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit
private abbrev cvqcPrivate7_sourcePrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)

def edge (shifted : Bool) (i : Fin 4) (bit : Bool) : Fin 11 :=
  cvqcPrivate7_sourcePrefix (if bit then (pairWire shifted i).2 else (pairWire shifted i).1)

private theorem cvqcPrivate7_edge_phys (shifted : Bool) (i : Fin 4) (b : Bool) :
    cvqcPrivate7_prefix11 (edge shifted i b) = bellEdgeBank fixedBasisLayout shifted (i, b) := by
  cases b <;> rfl

private theorem cvqcPrivate7_edge_ne (shifted : Bool) (r s : Fin 4) (a b : Bool) (h : (r, a) ≠ (s, b)) :
    edge shifted r a ≠ edge shifted s b := by
  intro he
  have hf := congrArg cvqcPrivate7_prefix11 he
  rw [cvqcPrivate7_edge_phys, cvqcPrivate7_edge_phys] at hf
  exact h ((bellEdgeBank fixedBasisLayout shifted).injective hf)

private theorem cvqcPrivate7_auxiliaryBasis_at (i : Qubits 11) (j : Fin 11) :
    auxiliaryBasis basisBodyFit i (cvqcPrivate7_prefix11 j) = i j :=
  Steane.replaceBits_inside cvqcPrivate7_prefix11 (fun _ => false) i j

private theorem cvqcPrivate7_auxiliaryBasis_edge (i : Qubits 11) (s : Bool) (r : Fin 4) (b : Bool) :
    auxiliaryBasis basisBodyFit i (bellEdgeBank fixedBasisLayout s (r, b)) = i (edge s r b) := by
  rw [← cvqcPrivate7_edge_phys, cvqcPrivate7_auxiliaryBasis_at]

/-- Expected copied Bell outcomes at the native physical report wires. -/
def bellCopied (s : Bool) (x : Qubits secondBodyWidth) : Prop :=
  x ∘ fixedBasisLayout.report = fun i => ((bellRoute s i).map (x ∘ fixedBasisLayout.data)).getD false

private def cvqcPrivate7_bellPreserved (s : Bool) (x : Qubits secondBodyWidth) (i : Qubits 11) : Prop :=
  ∀ j, (¬∃ r : Fin 4, ∃ b, bellEdgeBank fixedBasisLayout s (r, b) = j) →
    Steane.replaceBits fixedBasisLayout.report x (fun _ => false) j = auxiliaryBasis basisBodyFit i j

/-- The full Bell response has the exact four-edge kernel, the copied
physical report mask and clean spectator constraints. -/
theorem bellSeed_entry (s : Bool) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s) x i =
      if bellCopied s x ∧ cvqcPrivate7_bellPreserved s x i then
        ∏ r : Fin 4, bellKernel
          (x (bellEdgeBank fixedBasisLayout s (r, false))) (x (bellEdgeBank fixedBasisLayout s (r, true)))
          (i (edge s r false)) (i (edge s r true))
      else 0 := by
  rw [nativeSeedMatrix_apply]
  have hZero (z : Qubits secondBodyWidth) (j : Fin 9) (hj : z (fixedBasisLayout.report j) = true) :
      auxiliarySeed basisBodyFit (Pi.single i 1) z = 0 := by
    apply if_neg
    intro h
    have hWire : 11 ≤ (fixedBasisLayout.report j).val := by change 11 ≤ 12 + j.val; omega
    have hBit := h (fixedBasisLayout.report j) hWire
    rw [hj] at hBit
    exact Bool.noConfusion hBit
  rw [bellCircuit_run fixedBasisLayout s _ hZero, auxiliarySeed_single, rotatedBell_single]
  have hData (d : Fin 9) :
      Steane.replaceBits fixedBasisLayout.report x (fun _ => false) (fixedBasisLayout.data d) =
        x (fixedBasisLayout.data d) :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => fixedBasisLayout.disjoint d j hj.symm)
  have hFirst (r : Fin 4) :
      auxiliaryBasis basisBodyFit i (fixedBasisLayout.data (pairWire s r).1) = i (edge s r false) :=
    cvqcPrivate7_auxiliaryBasis_edge i s r false
  have hSecond (r : Fin 4) :
      auxiliaryBasis basisBodyFit i (fixedBasisLayout.data (pairWire s r).2) = i (edge s r true) :=
    cvqcPrivate7_auxiliaryBasis_edge i s r true
  simp only [hData, hFirst, hSecond, bellEdgeBank_first, bellEdgeBank_second]
  unfold bellCopied cvqcPrivate7_bellPreserved
  split_ifs <;> first | rfl | tauto

theorem bellSeed_uncopied (s : Bool) (x : Qubits secondBodyWidth) (i : Qubits 11)
    (h : ¬ bellCopied s x) : nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s) x i = 0 := by
  rw [bellSeed_entry, if_neg (fun hx => h hx.1)]

private theorem cvqcPrivate7_hMat_star (a b : Bool) : star (hMat a b) = hMat a b := by
  cases a <;> cases b <;> simp [hMat]

private theorem cvqcPrivate7_local_kernel_sum (w z : Axis) (x y u v : Bool) :
    (∑ a : Bool × Bool,
      bobLocalMeasurement w u a.1 * bobLocalMeasurement z v a.2 * star (bellKernel x y a.1 a.2)) =
    bellPairOverlap x y w z u v := by
  rw [Fintype.sum_prod_type]
  unfold bellPairOverlap
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (xor y a)]
  · have hx : xor (xor y a) a = y := by cases y <;> cases a <;> rfl
    simp only [bellKernel, hx, if_true, cvqcPrivate7_hMat_star]
  · intro b _ hb
    have hx : y ≠ xor b a := by
      intro h
      have he : xor (xor b a) a = b := by cases b <;> cases a <;> rfl
      exact hb (he.symm.trans (congrArg (fun v => xor v a) h.symm))
    simp only [bellKernel, if_neg hx, star_zero, mul_zero]
  · simp

/-- One forbidden edge already forces the exact full-register EPR amplitude
to vanish. Summing over its two live input bits leaves every other matrix
entry and the fixed workspace constraints unchanged. -/
theorem bellBasis_overlap_zero (s : Bool) (b : Basis 9) (x : Qubits secondBodyWidth)
    (v : Qubits 11) (r : Fin 4)
    (hEdge : bellPairOverlap
      (x (bellEdgeBank fixedBasisLayout s (r, false))) (x (bellEdgeBank fixedBasisLayout s (r, true)))
      (axes b (pairWire s r).1) (axes b (pairWire s r).2)
      (v (edge s r false)) (v (edge s r true)) = 0) :
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11)
      (nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s))
      (nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)) (basisOutcome v) x = 0 := by
  let p := edge s r false
  let q := edge s r true
  let hPQ : p ≠ q := cvqcPrivate7_edge_ne s r r false true (fun he => Bool.false_ne_true (congrArg Prod.snd he))
  let K (i : Qubits 11) (k : Fin 4) := bellKernel
    (x (bellEdgeBank fixedBasisLayout s (k, false))) (x (bellEdgeBank fixedBasisLayout s (k, true)))
    (i (edge s k false)) (i (edge s k true))
  let V (i : Qubits 11) (j : Fin 11) := basisLocal b j (v j) (i j)
  let U := nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s)
  let W := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)
  let setPair (i : Qubits 11) (z : Bool × Bool) :=
    Function.update (Function.update i p z.1) q z.2
  have hOff (i : Qubits 11) (z : Bool × Bool) (j : Fin 11)
      (hp : j ≠ p) (hq : j ≠ q) : setPair i z j = i j := by
    unfold setPair
    rw [Function.update_of_ne hq, Function.update_of_ne hp]
  have hSpec (i : Qubits 11) (z : Bool × Bool) (j : Fin secondBodyWidth)
      (hj : ¬∃ a : Fin 4, ∃ b, bellEdgeBank fixedBasisLayout s (a, b) = j) :
      auxiliaryBasis basisBodyFit (setPair i z) j = auxiliaryBasis basisBodyFit i j := by
    by_cases hJ : ∃ d, cvqcPrivate7_prefix11 d = j
    · obtain ⟨d, rfl⟩ := hJ
      rw [cvqcPrivate7_auxiliaryBasis_at, cvqcPrivate7_auxiliaryBasis_at]
      apply hOff
      · intro he
        exact hj ⟨r, false, (cvqcPrivate7_edge_phys s r false).symm.trans (congrArg cvqcPrivate7_prefix11 he.symm)⟩
      · intro he
        exact hj ⟨r, true, (cvqcPrivate7_edge_phys s r true).symm.trans (congrArg cvqcPrivate7_prefix11 he.symm)⟩
    · exact (Steane.replaceBits_outside cvqcPrivate7_prefix11 (fun _ => false) (setPair i z) j hJ).trans
        (Steane.replaceBits_outside cvqcPrivate7_prefix11 (fun _ => false) i j hJ).symm
  rw [eprOutput_apply]
  have hSum : (∑ i : Qubits 11, W (basisOutcome v) i * star (U x i)) = 0 := by
    apply cvqcPrivate7_pair_sum_zero p q hPQ
    intro i
    by_cases hc : bellCopied s x ∧ cvqcPrivate7_bellPreserved s x i
    · let R := (∏ j ∈ (Finset.univ.erase p).erase q, V i j) *
        star (∏ k ∈ Finset.univ.erase r, K i k)
      have hTerm (z : Bool × Bool) :
          let t := Function.update (Function.update i p z.1) q z.2
          W (basisOutcome v) t * star (U x t) =
            R * (bobLocalMeasurement (axes b (pairWire s r).1) (v p) z.1 *
              bobLocalMeasurement (axes b (pairWire s r).2) (v q) z.2 *
              star (bellKernel (x (bellEdgeBank fixedBasisLayout s (r, false)))
                (x (bellEdgeBank fixedBasisLayout s (r, true))) z.1 z.2)) := by
        intro t
        have hAt (j : Fin 11) (hp : j ≠ p) (hq : j ≠ q) : t j = i j := hOff i z j hp hq
        have hB : bellCopied s x ∧ cvqcPrivate7_bellPreserved s x t :=
          ⟨hc.1, fun j hj => (hc.2 j hj).trans (hSpec i z j hj).symm⟩
        have hP : t p = z.1 := (Function.update_of_ne hPQ _ _).trans (Function.update_self ..)
        have hQ : t q = z.2 := Function.update_self ..
        have hU : U x t = K t r * ∏ k ∈ Finset.univ.erase r, K i k := by
          change nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s) x t = _
          rw [bellSeed_entry, if_pos hB]
          change (∏ k : Fin 4, K t k) = _
          rw [← Finset.mul_prod_erase Finset.univ (K t) (Finset.mem_univ r)]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hk' := (Finset.mem_erase.mp hk).1
          unfold K
          rw [hAt _ (cvqcPrivate7_edge_ne s k r false false (fun h => hk' (congrArg Prod.fst h)))
              (cvqcPrivate7_edge_ne s k r false true (fun h => Bool.false_ne_true (congrArg Prod.snd h))),
            hAt _ (cvqcPrivate7_edge_ne s k r true false (fun h => Bool.noConfusion (congrArg Prod.snd h)))
              (cvqcPrivate7_edge_ne s k r true true (fun h => hk' (congrArg Prod.fst h)))]
        have hW : W (basisOutcome v) t = V t p * (V t q * ∏ j ∈ (Finset.univ.erase p).erase q, V i j) := by
          change nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b) (basisOutcome v) t = _
          rw [basisSeed_tensor]
          change (∏ j : Fin 11, V t j) = _
          rw [← Finset.mul_prod_erase Finset.univ (V t) (Finset.mem_univ p),
            ← Finset.mul_prod_erase (Finset.univ.erase p) (V t) (Finset.mem_erase.mpr ⟨hPQ.symm, Finset.mem_univ _⟩)]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          have hq := (Finset.mem_erase.mp hj).1
          have hp := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          exact congrArg (basisLocal b j (v j)) (hAt j hp hq)
        have hp : basisLocal b p = bobLocalMeasurement (axes b (pairWire s r).1) :=
          basisLocal_bank b (pairWire s r).1
        have hq : basisLocal b q = bobLocalMeasurement (axes b (pairWire s r).2) :=
          basisLocal_bank b (pairWire s r).2
        rw [hU, hW]
        simp only [R, K, V, show edge s r false = p from rfl, show edge s r true = q from rfl, hP, hQ,
          hp, hq, star_mul]
        ring
      simp_rw [hTerm]
      rw [← Finset.mul_sum, cvqcPrivate7_local_kernel_sum, hEdge, mul_zero]
    · apply Finset.sum_eq_zero
      intro z _
      let t := Function.update (Function.update i p z.1) q z.2
      have hB : ¬ (bellCopied s x ∧ cvqcPrivate7_bellPreserved s x t) := by
        intro h
        exact hc ⟨h.1, fun j hj => (h.2 j hj).trans (hSpec i z j hj)⟩
      change W (basisOutcome v) t * star (U x t) = 0
      have hz : U x t = 0 := by
        change nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s) x t = _
        rw [bellSeed_entry, if_neg hB]
      rw [hz, star_zero, mul_zero]
  rw [hSum, mul_zero]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCombinationSwitching


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Right insertion and removal use the same native combination experiment.
Each branch of the sum is a unitary circuit, so its norm bound follows from
the number of words in the experiment. -/
theorem sourceQuestionError_combination_switching {n k : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ z, (∑ j, runLayered (words j) z) = D *ᵥ z)
    (q qMatch : Question 9) (hFit : q.jointSize ≤ 3) (hMatchFit : qMatch.jointSize ≤ 3)
    (msg : Str) (mask : List (Fin B.outW.length)) (gateCap : ℕ) (ε η : ℝ)
    (expected : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length → Bool)
    (hDefect :
      let ℓ := Question.frameWidth 9
      let read := parityReport (mask.map Fin.val)
      (∑ r, bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = expected r))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first (qMatch.fixedCode ℓ) (runLayered prep (zeroState n)) r)) ≤ ε)
    (hSize : ∀ j, numInstr (B.nativeParityReflection msg mask) + numInstr (words j) ≤ gateCap)
    (hHide : SourceCombinationHiding S κ L first prep k gateCap η) :
    let U := B.responseSign msg (parityReport (mask.map Fin.val))
    let loss := ((2 : ℝ) ^ k)^2 * (8 * ε + 3 * η)
    sourceQuestionError S κ L first prep q (D * U) ≤ 2 * sourceQuestionError S κ L first prep q D + loss ∧
    sourceQuestionError S κ L first prep q D ≤ 2 * sourceQuestionError S κ L first prep q (D * U) + loss := by
  dsimp only
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first (qMatch.fixedCode ℓ) (runLayered prep (zeroState n))
  let read := parityReport (mask.map Fin.val)
  let U := B.responseSign msg read
  let lift := B.nativeParityReflection msg mask
  let W : Qubits k → Layered n := fun j => lift ++ words j
  let M : ℝ := ((2 : ℝ) ^ k)^2
  have hNorm (z : QState n) : bornWeight (D.mulVecLin z) ≤ M * bornWeight z := by
    change bornWeight (D *ᵥ z) ≤ _
    rw [← hD]
    have h := bornWeight_sum_le_card fun j => runLayered (words j) z
    change _ ≤ (Fintype.card (Qubits k) : ℝ) * ∑ j, bornWeight (runLayered (words j) z) at h
    have hEach (j : Qubits k) : bornWeight (runLayered (words j) z) = bornWeight z :=
      runLayered_preserves_born_weight _ _
    simp only [hEach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
    simpa only [M, pow_two, mul_assoc] using h
  have hStep (j : Qubits k) (z : QState n) : runLayered (W j) z = runLayered (words j) (U *ᵥ z) := by
    change runLayered (lift ++ words j) z = _
    rw [show runLayered (lift ++ words j) z = runLayered (words j) (runLayered lift z) from List.foldl_append,
      show runLayered lift z = U *ᵥ z from B.nativeParityReflection_run _ _ _]
  have hW (z : QState n) : (∑ j, runLayered (W j) z) = (D * U) *ᵥ z := by
    simp only [hStep, hD, Matrix.mulVec_mulVec]
  have hSizeW (j : Qubits k) : numInstr (W j) ≤ gateCap := by simpa [W, lift, numInstr] using hSize j
  let pair : Bool → Question 9 := fun b => if b then qMatch else q
  have hPair (b : Bool) : (pair b).jointSize ≤ 3 := by cases b <;> assumption
  have hPlain := sourceError_combination_hiding S κ L first prep words gateCap D hD pair hPair η
    (fun j => (Nat.le_add_left _ _).trans (hSize j)) hHide
  have hMoved := sourceError_combination_hiding S κ L first prep W gateCap (D * U) hW pair hPair η hSizeW hHide
  let E (p : Question 9) := sourceQuestionError S κ L first prep p
  change |E q D - E qMatch D| ≤ M * η at hPlain
  change |E q (D * U) - E qMatch (D * U)| ≤ M * η at hMoved
  let defect (r : R) := bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = expected r))) *ᵥ φ r)
  have hLocal (r : R) := switching_branch D.mulVecLin (fun z => U *ᵥ z) (φ r) (expected r) M hNorm
  have hMove (r : R) : bornWeight ((D * U) *ᵥ φ r) ≤ 2 * bornWeight (D *ᵥ φ r) + 8 * M * defect r := by
    have h := (hLocal r).1
    change bornWeight (D *ᵥ (U *ᵥ φ r)) ≤ 2 * bornWeight (D *ᵥ φ r) + 2 * M *
      bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) at h
    rw [Matrix.mulVec_mulVec, show bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) = 4 * defect r from
      B.responseSign_bit_branch_defect msg (expected r) read (φ r)] at h
    linarith only [h]
  have hStay (r : R) : bornWeight (D *ᵥ φ r) ≤ 2 * bornWeight ((D * U) *ᵥ φ r) + 8 * M * defect r := by
    have h := (hLocal r).2
    change bornWeight (D *ᵥ φ r) ≤ 2 * bornWeight (D *ᵥ (U *ᵥ φ r)) + 2 * M *
      bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) at h
    rw [Matrix.mulVec_mulVec, show bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) = 4 * defect r from
      B.responseSign_bit_branch_defect msg (expected r) read (φ r)] at h
    linarith only [h]
  have hm := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hMove r
  have hs := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hStay r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hm hs
  change E qMatch (D * U) ≤ 2 * E qMatch D + 8 * M * ∑ r, defect r at hm
  change E qMatch D ≤ 2 * E qMatch (D * U) + 8 * M * ∑ r, defect r at hs
  have hMiss : (∑ r, defect r) ≤ ε := hDefect
  have hFact := mul_le_mul_of_nonneg_left hMiss (by positivity : 0 ≤ 8 * M)
  obtain ⟨hp₀, hp₁⟩ := abs_le.mp hPlain
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hMoved
  change E q (D * U) ≤ 2 * E q D + M * (8 * ε + 3 * η) ∧
    E q D ≤ 2 * E q (D * U) + M * (8 * ε + 3 * η)
  constructor <;> linarith only [hm, hs, hp₀, hp₁, hu₀, hu₁, hFact]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationLeafSoundness


set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

inductive ConjugationObservable
  | a | b | r | controlled | controlX | controlZ | productX
  deriving DecidableEq

abbrev ConjugationLabels := ParityLabel 9 × ParityLabel 9 × ParityLabel 9

def ConjugationObservable.label (p : ConjugationLabels) : ConjugationObservable → Small 9
  | .a => .parity p.1
  | .b => .parity p.2.1
  | .r => .parity p.2.2
  | .controlled => .conjugate p.1 p.2.1
  | .controlX => .auxiliaryX
  | .controlZ => .auxiliaryZ
  | .productX => .productX p.2.2

def ConjugationObservable.question (p : ConjugationLabels) (o : ConjugationObservable) : Question 9 :=
  .small (.small (o.label p))

def conjugationCommutationPair (i : Fin 4) : ConjugationObservable × ConjugationObservable :=
  ![(.productX, .controlled), (.a, .controlX), (.b, .controlX), (.r, .controlZ)] i

private def cvqcPrivate9_conjugationCommutationSlot (i : Fin 4) : Fin 5 := ![0, 2, 3, 4] i

private theorem cvqcPrivate9_conjugationTrial_loss_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (relation : Fin 3) (a b : Qubits 9) (coin : ConjugationCoins) :
    let p := sourceConjugationLabels relation a b
    let T := conjugation p.1 p.2.1 p.2.2 coin
    let ψ := runLayered prep (zeroState n)
    bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ sourceLocalLoss bits ε η := by
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  obtain ⟨c, hc, he⟩ := sourceTrial_conjugationLeaf (sampleSourceCoins 0 (fun i => i.elim0)) relation a b coin
  exact ⟨c, by rw [hc]; decide, he⟩

/-- All four commutation clauses of every literal Protocol 4 instance. -/
theorem conjugationCommutator_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η)
    (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (i : Fin 4) :
    let p := sourceConjugationLabels relation a b
    let ⟨x, y⟩ := conjugationCommutationPair i
    let U := smallAnswerMatrix B (x.question p)
    let V := smallAnswerMatrix B (y.question p)
    sourceQuestionError S κ L first prep q (U * V - V * U) ≤ 128 * sourceLocalLoss bits ε η + 4 * η := by
  let p := sourceConjugationLabels relation a b
  let x := (conjugationCommutationPair i).1.label p
  let y := (conjugationCommutationPair i).2.label p
  have h := commutation_error_of_hiding S κ L first B prep x y hOut q hFit decode (sourceLocalLoss bits ε η) η
    (fun j => by
      let cs : CommutationCoins := ⟨j, 0, 0, false, false, false⟩
      let coin : ConjugationCoins := ⟨0, cvqcPrivate9_conjugationCommutationSlot i, cs, 0, false, 0, false, false⟩
      have hl := cvqcPrivate9_conjugationTrial_loss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b coin
      have he : conjugation p.1 p.2.1 p.2.2 coin = commutation x y j := by
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi with rfl | rfl | rfl | rfl <;> rfl
      change _ - ((conjugation p.1 p.2.1 p.2.2 coin).questionSet _ decode).testScore S κ L first B _ ≤ _ at hl
      rw [he] at hl
      exact hl) hHide
  exact h

theorem conjugationControl_anticommutator_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η)
    (wire : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) :
    let X := smallAnswerMatrix B (.small (.small .auxiliaryX))
    let Z := smallAnswerMatrix B (.small (.small .auxiliaryZ))
    sourceQuestionError S κ L first prep q (X * Z + Z * X) ≤ 5184 * sourceLocalLoss bits ε η + 704 * η := by
  apply magicSquare_anticommutator_of_hiding S κ L first B prep .auxiliaryX .auxiliaryZ wire hOut q hFit decode
    (sourceLocalLoss bits ε η) η _ hHide
  intro column line slot
  let p := sourceConjugationLabels relation a b
  let row := if column then slot else line
  let col := if column then line else slot
  let cs : CommutationCoins := ⟨false, row, col, column, false, false⟩
  let coin : ConjugationCoins := ⟨0, 1, cs, 0, false, 0, false, false⟩
  have hl := cvqcPrivate9_conjugationTrial_loss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b coin
  have he : conjugation p.1 p.2.1 p.2.2 coin = magicLineTrial .auxiliaryX .auxiliaryZ column line slot := by
    cases column <;> rfl
  change _ - ((conjugation p.1 p.2.1 p.2.2 coin).questionSet _ decode).testScore S κ L first B _ ≤ _ at hl
  rw [he] at hl
  exact hl

private def cvqcPrivate9_conjugationMarginalTrial (p : ConjugationLabels) : ConjugationObservable → Trial 9
  | .a => conjugateCharacterization p.1 p.2.1 0 false
  | .b => conjugateCharacterization p.1 p.2.1 1 true
  | .r => productXCharacterization p.2.2 0
  | .controlled => conjugateCharacterization p.1 p.2.1 2 false
  | .controlX => productXCharacterization p.2.2 1
  | .controlZ => conjugateCharacterization p.1 p.2.1 3 false
  | .productX => productXCharacterization p.2.2 2

private def cvqcPrivate9_conjugationMarginalCoins : ConjugationObservable → ConjugationCoins
  | .a => ⟨1, 0, ⟨false, 0, 0, false, false, false⟩, 0, false, 0, true, false⟩
  | .b => ⟨1, 0, ⟨false, 0, 0, false, false, false⟩, 1, true, 0, true, false⟩
  | .r => ⟨2, 0, ⟨false, 0, 0, false, false, false⟩, 0, false, 0, true, false⟩
  | .controlled => ⟨1, 0, ⟨false, 0, 0, false, false, false⟩, 2, false, 0, true, false⟩
  | .controlX => ⟨2, 0, ⟨false, 0, 0, false, false, false⟩, 0, false, 1, true, false⟩
  | .controlZ => ⟨1, 0, ⟨false, 0, 0, false, false, false⟩, 3, false, 0, true, false⟩
  | .productX => ⟨2, 0, ⟨false, 0, 0, false, false, false⟩, 0, false, 2, true, false⟩

/-- The single-bit marginal of Protocol 4 that licenses each right insertion. -/
theorem conjugationMarginal_mismatch_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (relation : Fin 3) (a b : Qubits 9) (o : ConjugationObservable) :
    let ℓ := Question.frameWidth 9
    let q := o.question (sourceConjugationLabels relation a b)
    let ψ := runLayered prep (zeroState n)
    (∑ rec : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - B.responseEffect q.code
        (fun z => decide (reportBit z = reportBit (decodedLabel S κ L ℓ rec (q.fixedCode ℓ) decode)))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ rec)) ≤ sourceLocalLoss bits ε η := by
  let p := sourceConjugationLabels relation a b
  let T := cvqcPrivate9_conjugationMarginalTrial p o
  let coin := cvqcPrivate9_conjugationMarginalCoins o
  have hAnswer : T.first.answerBits = 1 := by cases o <;> rfl
  have hFrame : T.first.jointSize ≤ 3 := by cases o <;> exact Nat.zero_le _
  have hQuestion : T.first = o.question p := by cases o <;> rfl
  have hTrial : conjugation p.1 p.2.1 p.2.2 coin = wrapConsistency T true false := by cases o <;> rfl
  have hl := cvqcPrivate9_conjugationTrial_loss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b coin
  change _ - ((conjugation p.1 p.2.1 p.2.2 coin).questionSet _ decode).testScore S κ L first B _ ≤ _ at hl
  rw [hTrial] at hl
  have h := (firstMarginal_reportBit_loss S κ L first B prep decode T hAnswer hFrame).trans hl
  rwa [hQuestion] at h

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeParityTensor


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The single-site reflection induced by the native ordered axis readout. -/
def axisMatrix (w : Axis) : Matrix Bool Bool ℂ :=
  (bobLocalMeasurement w)ᴴ * (Matrix.diagonal answerSign * bobLocalMeasurement w)

private theorem cvqcPrivate10_apply1_product {n : ℕ} (U V : Matrix Bool Bool ℂ) (i : Fin n) (φ : QState n) :
    apply1 U i (apply1 V i φ) = apply1 (U * V) i φ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem cvqcPrivate10_apply1_identity {n : ℕ} (i : Fin n) (φ : QState n) :
    apply1 (1 : Matrix Bool Bool ℂ) i φ = φ := by
  funext x
  simp [apply1, Matrix.one_apply]

private theorem cvqcPrivate10_apply1_sign {n : ℕ} (i : Fin n) (φ : QState n) (x : Qubits n) :
    apply1 (Matrix.diagonal answerSign) i φ x = answerSign (x i) * φ x := by
  simp [apply1, Matrix.diagonal_apply]

private theorem cvqcPrivate10_bobAxisWord_inverse {n : ℕ} (i : Fin n) (w : Axis) (φ : QState n) :
    runLayered (inverseNativeCircuit [bobAxisWord i w]) φ = apply1 (bobLocalMeasurement w)ᴴ i φ := by
  let v := apply1 (bobLocalMeasurement w)ᴴ i φ
  have hu : bobLocalMeasurement w * (bobLocalMeasurement w)ᴴ = 1 :=
    mul_eq_one_comm.mp (bobLocalMeasurement_unitary w)
  have he : runLayered [bobAxisWord i w] v = φ := by
    change runLayer (bobAxisWord i w) v = _
    rw [bobAxisWord_run]
    unfold v
    rw [cvqcPrivate10_apply1_product, hu, cvqcPrivate10_apply1_identity]
  calc
    _ = runLayered (inverseNativeCircuit [bobAxisWord i w]) (runLayered [bobAxisWord i w] v) :=
      congrArg (runLayered _) he.symm
    _ = _ := inverseNativeCircuit_run _ _

/-- The native reflection word realizes precisely the single-site matrix,
including phase-sensitive Y, F and G. -/
theorem axisReflection_matrix {n : ℕ} (i : Fin n) (w : Axis) (φ : QState n) :
    runLayer (axisReflection i w) φ = apply1 (axisMatrix w) i φ := by
  rw [axisReflection_run, cvqcPrivate10_bobAxisWord_inverse]
  simp_rw [← cvqcPrivate10_apply1_sign i (apply1 (bobLocalMeasurement w) i φ)]
  rw [cvqcPrivate10_apply1_product, cvqcPrivate10_apply1_product]
  rw [axisMatrix, Matrix.mul_assoc]

private theorem cvqcPrivate10_sourceTag_difference (w : Axis) :
    sourceTagState (w, false) - sourceTagState (w, true) =
      (![pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG] : Fin 5 → Matrix Bool Bool ℂ) w := by
  rw [sourceTagState_formula, sourceTagState_formula]
  ext i j
  simp only [Bool.false_eq_true, if_false, if_true, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- The physical axis operator has the same named matrices as the source
projectors used elsewhere in the formalization. -/
theorem axisMatrix_eq (w : Axis) :
    axisMatrix w = (![pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG] : Fin 5 → Matrix Bool Bool ℂ) w := by
  rw [← cvqcPrivate10_sourceTag_difference w, ← bobLocalMeasurement_dyad w false, ← bobLocalMeasurement_dyad w true]
  ext i j
  rw [axisMatrix, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_mul,
    Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_bool, answerSign,
    Bool.false_eq_true, if_false, if_true]
  ring

theorem axisMatrix_measured (w : Axis) :
    bobLocalMeasurement w * axisMatrix w = Matrix.diagonal answerSign * bobLocalMeasurement w := by
  have hu : bobLocalMeasurement w * (bobLocalMeasurement w)ᴴ = 1 :=
    mul_eq_one_comm.mp (bobLocalMeasurement_unitary w)
  rw [axisMatrix, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem cvqcPrivate10_parityWord_fold (b : Basis 9) (mask : Qubits 9) (φ : QState 9) :
    runLayer (parityWord (b, mask)) φ =
      ((List.finRange 9).filter mask).foldl (fun f i => apply1 (axisMatrix (axes b i)) i f) φ := by
  unfold parityWord
  generalize (List.finRange 9).filter mask = w
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih =>
    simp only [List.flatMap_cons, runLayer, List.foldl_append, List.foldl_cons]
    change runLayer (w.flatMap fun i => axisReflection i (axes b i))
      (runLayer (axisReflection i (axes b i)) φ) = _
    rw [axisReflection_matrix, ih]

def parityLocal (b : Basis 9) (mask : Qubits 9) (i : Fin 9) : Matrix Bool Bool ℂ :=
  if mask i then axisMatrix (axes b i) else 1

/-- Every native parity word has exactly the tensor entries of the measured
axis on selected sites and the identity on all other source sites. -/
theorem parityWord_tensor (b : Basis 9) (mask : Qubits 9) (x y : Qubits 9) :
    runLayer (parityWord (b, mask)) (Pi.single y 1) x =
      ∏ i : Fin 9, parityLocal b mask i (x i) (y i) := by
  let l := (List.finRange 9).filter mask
  have hMem (i : Fin 9) : i ∈ l ↔ mask i = true := by simp [l]
  let e := Function.Embedding.refl (Fin 9)
  have hR := rotations_single e (fun i => axisMatrix (axes b i)) l ((List.nodup_finRange 9).filter _) y x
  change l.foldl (fun f i => apply1 (axisMatrix (axes b i)) i f) (Pi.single y 1) x = _ at hR
  rw [cvqcPrivate10_parityWord_fold, hR]
  have hOff :
      (∀ j, (¬∃ i ∈ l, e i = j) → x j = y j) ↔ ∀ j, mask j = false → x j = y j := by
    constructor
    · intro h j hm
      apply h j
      rintro ⟨i, hi, he⟩
      change i = j at he
      subst i
      exact Bool.false_ne_true (hm.symm.trans ((hMem j).mp hi))
    · intro h j hn
      apply h j
      exact Bool.eq_false_of_not_eq_true (fun hm => hn ⟨j, (hMem j).mpr hm, rfl⟩)
  rw [if_congr hOff rfl rfl]
  by_cases hx : ∀ j, mask j = false → x j = y j
  · rw [if_pos hx]
    symm
    calc
      _ = ∏ i ∈ l.toFinset, parityLocal b mask i (x i) (y i) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hi
        have hm : mask i = false := Bool.eq_false_of_not_eq_true (fun h => hi (List.mem_toFinset.mpr ((hMem i).mpr h)))
        simp only [parityLocal, hm, Bool.false_eq_true, if_false, Matrix.one_apply, if_pos (hx i hm)]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i hi
        change parityLocal b mask i (x i) (y i) = axisMatrix (axes b i) (x i) (y i)
        rw [parityLocal, if_pos ((hMem i).mp (List.mem_toFinset.mp hi))]
  · rw [if_neg hx]
    push Not at hx
    obtain ⟨i, hi, hxy⟩ := hx
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa only [parityLocal, hi, Bool.false_eq_true, if_false] using
      (Matrix.one_apply_ne hxy : (1 : Matrix Bool Bool ℂ) (x i) (y i) = 0)

/-- The matrix of a full selected-word reflection on the nine live source sites. -/
def parityMatrix (b : Basis 9) (mask : Qubits 9) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  Matrix.of fun x y => ∏ i, parityLocal b mask i (x i) (y i)

/-- The ordered full-basis rotation before the copied readout. -/
def bankRotation (b : Basis 9) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  Matrix.of fun x y => ∏ i, bobLocalMeasurement (axes b i) (x i) (y i)

theorem parityMatrix_native (b : Basis 9) (mask : Qubits 9) :
    nativeSeedMatrix (Nat.le_refl 9) [parityWord (b, mask)] = parityMatrix b mask := by
  ext x y
  rw [nativeSeedMatrix_apply]
  have he : auxiliaryBasis (Nat.le_refl 9) y = y := by
    funext j
    exact Steane.replaceBits_inside (Fin.castLEEmb (Nat.le_refl 9)) (fun _ => false) y j
  rw [auxiliarySeed_single, he]
  exact parityWord_tensor b mask x y

theorem sign_sum {ι : Type*} (s : Finset ι) (b : ι → Bool) :
    answerSign (∑ i ∈ s, b i) = ∏ i ∈ s, answerSign (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [answerSign]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    change answerSign (xor (b i) (∑ j ∈ s, b j)) = _
    rw [answerSign_xor, ih]

/-- The reported parity diagonalizes the implemented native parity word in
every mixed or pure basis. -/
theorem parityMatrix_measured (b : Basis 9) (mask : Qubits 9) :
    bankRotation b * parityMatrix b mask =
      Matrix.diagonal (fun x => answerSign (dotBits x mask)) * bankRotation b := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [bankRotation, parityMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin 9) (t : Bool) =>
    bobLocalMeasurement (axes b j) (x j) t * parityLocal b mask j t (y j))]
  rw [dotBits, sign_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hEntry :
      (∑ t : Bool, bobLocalMeasurement (axes b j) (x j) t * parityLocal b mask j t (y j)) =
        (bobLocalMeasurement (axes b j) * parityLocal b mask j) (x j) (y j) :=
    (Matrix.mul_apply ..).symm
  rw [hEntry]
  cases hm : mask j
  · simp [parityLocal, hm, answerSign]
  · rw [parityLocal, if_pos hm, axisMatrix_measured, Matrix.diagonal_mul, Bool.and_true]

theorem axisMatrix_hermitian (w : Axis) : (axisMatrix w)ᴴ = axisMatrix w := by
  have hStar : star answerSign = answerSign := by
    funext a
    cases a <;> simp [answerSign]
  simp only [axisMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    hStar, Matrix.mul_assoc]

theorem parityMatrix_hermitian (b : Basis 9) (mask : Qubits 9) :
    (parityMatrix b mask)ᴴ = parityMatrix b mask := by
  ext x y
  simp only [parityMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hm : mask j
  · simp [parityLocal, hm, Matrix.one_apply, eq_comm]
  · rw [parityLocal, if_pos hm]
    exact congrFun (congrFun (axisMatrix_hermitian (axes b j)) (x j)) (y j)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeProbeKernel


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate11_auxiliarySeed_work_zero {k m : ℕ} (h : k ≤ m) (φ : QState k)
    (j : Fin m) (hj : k ≤ j.val) (x : Qubits m) (hx : x j = true) : auxiliarySeed h φ x = 0 := by
  apply if_neg
  intro he
  exact Bool.noConfusion ((he j hj).symm.trans hx)

/-- The native probe's outcome branch is the exact linear combination of
the unchanged input and the placed observable word. -/
theorem wordMeasurement_seed_entry {k n m : ℕ} (h : k ≤ m) (L : ControlledWordLayout n m)
    (hControl : k ≤ L.control.val) (hScratch : k ≤ L.scratch.val) (w : List (Instr n))
    (x : Qubits m) (i : Qubits k) :
    nativeSeedMatrix h (wordMeasurement L w) x i =
      if x L.scratch then 0 else
        let y := Function.update x L.control false
        (nativeSeedMatrix h [] y i + answerSign (x L.control) *
          nativeSeedMatrix h [w.map (Steane.embedInstr L.data)] y i) / 2 := by
  let ψ := auxiliarySeed h (Pi.single i (1 : ℂ))
  let y := Function.update x L.control false
  have hInitial : nativeSeedMatrix h [] y i = ψ y := nativeSeedMatrix_apply h [] y i
  rw [nativeSeedMatrix_apply]
  cases hs : x L.scratch
  · have hProbe := wordMeasurement_run L w ψ (fun z => cvqcPrivate11_auxiliarySeed_work_zero h _ _ hControl z) x hs
    dsimp only at hProbe
    rw [hProbe]
    simp only [Bool.false_eq_true, if_false]
    rw [hInitial, nativeSeedMatrix_apply]
    have h := embedRun_update L.data w L.control L.controlOffData ψ x false
    rw [← h]
    rfl
  · simp only [if_true]
    exact wordMeasurement_clean L w ψ (fun z => cvqcPrivate11_auxiliarySeed_work_zero h _ _ hScratch z) x hs

/-- The probe rule holds after the opposite half of the EPR input has
undergone any native measurement. This permits checking answers using
the right eigenvector equation for the observable. -/
theorem wordMeasurement_eprOutput {k n m l : ℕ} (h : k ≤ m) (L : ControlledWordLayout n m)
    (hControl : k ≤ L.control.val) (hScratch : k ≤ L.scratch.val) (w : List (Instr n))
    (c : ℂ) (V : Matrix (Qubits l) (Qubits k) ℂ) (x : Qubits m) (b : Qubits l) :
    eprOutput c (nativeSeedMatrix h (wordMeasurement L w)) V b x =
      if x L.scratch then 0 else
        let y := Function.update x L.control false
        (eprOutput c (nativeSeedMatrix h []) V b y +
          answerSign (x L.control) * eprOutput c (nativeSeedMatrix h [w.map (Steane.embedInstr L.data)]) V b y) / 2 := by
  let y := Function.update x L.control false
  let U := nativeSeedMatrix h []
  let W := nativeSeedMatrix h [w.map (Steane.embedInstr L.data)]
  have hSign : star (answerSign (x L.control)) = answerSign (x L.control) := by
    cases x L.control <;> simp [answerSign]
  rw [eprOutput_apply]
  simp_rw [wordMeasurement_seed_entry h L hControl hScratch w]
  cases hs : x L.scratch
  · simp only [Bool.false_eq_true, if_false, eprOutput_apply, star_div₀, star_add, star_mul, hSign, star_ofNat]
    change c * (∑ i, V b i * ((star (U y i) + star (W y i) * answerSign (x L.control)) / 2)) =
      ((c * ∑ i, V b i * star (U y i)) + answerSign (x L.control) * (c * ∑ i, V b i * star (W y i))) / 2
    have hTerm (i : Qubits k) :
        V b i * ((star (U y i) + star (W y i) * answerSign (x L.control)) / 2) =
          (V b i * star (U y i) + answerSign (x L.control) * (V b i * star (W y i))) / 2 := by ring
    simp_rw [hTerm]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationSwitching


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem conjugationCombination_switch_of_score {n k : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (o : ConjugationObservable) (gateCap : ℕ)
    (words : Qubits k → Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ z, (∑ j, runLayered (words j) z) = D *ᵥ z)
    (hSize : ∀ j, numInstr (smallAnswerWord B (o.question (sourceConjugationLabels relation a b)) hOut) +
      numInstr (words j) ≤ gateCap)
    (hHide : SourceCombinationHiding S κ L first prep k gateCap η) :
    let U := smallAnswerMatrix B (o.question (sourceConjugationLabels relation a b))
    let E := sourceQuestionError S κ L first prep q
    let loss := ((2 : ℝ) ^ k)^2 * (8 * sourceLocalLoss bits ε η + 3 * η)
    E (D * U) ≤ 2 * E D + loss ∧ E D ≤ 2 * E (D * U) + loss := by
  let w := o.question (sourceConjugationLabels relation a b)
  let mask : List (Fin B.outW.length) := [⟨0, hOut⟩]
  let ℓ := Question.frameWidth 9
  have hMatch := conjugationMarginal_mismatch_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b o
  have hW : w.jointSize ≤ 3 := Nat.zero_le _
  have h := sourceQuestionError_combination_switching S κ L first B prep words D hD q w hFit hW w.code mask
    gateCap (sourceLocalLoss bits ε η) η (fun rec => reportBit (decodedLabel S κ L ℓ rec (w.fixedCode ℓ) decode))
    (by rw [parityReport_head]; exact hMatch) hSize hHide
  dsimp only at h
  rw [parityReport_head] at h
  exact h

theorem conjugationDifference_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (o : ConjugationObservable) (gateCap : ℕ)
    (u v : Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ z, runLayered u z - runLayered v z = D *ᵥ z)
    (hSize : numInstr u + numInstr v +
      2 * numInstr (smallAnswerWord B (o.question (sourceConjugationLabels relation a b)) hOut) ≤ gateCap)
    (hHide : SourceDifferenceHiding S κ L first prep gateCap η) :
    let U := smallAnswerMatrix B (o.question (sourceConjugationLabels relation a b))
    let E := sourceQuestionError S κ L first prep q
    E (D * U) ≤ 2 * E D + 32 * sourceLocalLoss bits ε η + 12 * η := by
  let w := o.question (sourceConjugationLabels relation a b)
  let mask : List (Fin B.outW.length) := [⟨0, hOut⟩]
  let ℓ := Question.frameWidth 9
  have hMatch := conjugationMarginal_mismatch_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b o
  have hW : w.jointSize ≤ 3 := Nat.zero_le _
  have h := sourceQuestionError_native_switching S κ L first B prep u v D hD q w hFit hW w.code mask gateCap
    (sourceLocalLoss bits ε η) η (fun rec => reportBit (decodedLabel S κ L ℓ rec (w.fixedCode ℓ) decode))
    (by rw [parityReport_head]; exact hMatch) hSize hHide
  rw [parityReport_head] at h
  exact h

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNControlledCombination


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def controlProjection {A : Type*} [DecidableEq A] (Zc : Matrix A A ℂ) (b : Bool) : Matrix A A ℂ :=
  (1 / 2 : ℂ) • (1 + answerSign b • Zc)

theorem controlProjection_responseEffect {n : ℕ} (B : RoundStep n) (q : Question 9) (b : Bool) :
    controlProjection (smallAnswerMatrix B q) b =
      B.responseEffect q.code (fun s => decide (reportBit s = b)) := by
  have hTwo (M : Matrix (Qubits n) (Qubits n) ℂ) : (2 : ℝ) • M = (2 : ℂ) • M := by
    ext x y
    simp [Complex.real_smul, smul_eq_mul]
  have hTrue : (fun s => decide (reportBit s = true)) = reportBit := by
    funext s
    cases reportBit s <;> rfl
  have hFalse : (fun s => decide (reportBit s = false)) = fun s => !reportBit s := by
    funext s
    cases reportBit s <;> rfl
  cases b
  · simp only [controlProjection, smallAnswerMatrix, answerSign, Bool.false_eq_true, if_false, one_smul,
      RoundStep.responseSign, hFalse, B.responseEffect_compl]
    rw [hTwo]
    module
  · simp only [controlProjection, smallAnswerMatrix, answerSign, if_true, neg_one_smul,
      RoundStep.responseSign, hTrue]
    rw [hTwo]
    module

noncomputable def controlledComparisonMatrix {n : ℕ} (B : RoundStep n) (p r : ParityLabel 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let A := smallAnswerMatrix B (.small (.small (.parity p)))
  let D := smallAnswerMatrix B (.small (.small (.parity r)))
  let C := smallAnswerMatrix B (.small (.small (.conjugate p r)))
  let Zc := smallAnswerMatrix B (.small (.small .auxiliaryZ))
  C - (A * controlProjection Zc false + D * controlProjection Zc true)

def controlledCombinationWords {n : ℕ} (B : RoundStep n) (p r : ParityLabel 9)
    (wire : Fin n) (h : 0 < B.outW.length) : Fin 8 → Layered n :=
  let A := smallAnswerWord B (.small (.small (.parity p))) h
  let D := smallAnswerWord B (.small (.small (.parity r))) h
  let C := smallAnswerWord B (.small (.small (.conjugate p r))) h
  let Z := smallAnswerWord B (.small (.small .auxiliaryZ)) h
  let m := nativeNegation wire
  ![C, C, A ++ m, (Z ++ A) ++ m, D ++ m, Z ++ D, [], m]

def controlledCombinationGateCap {n : ℕ} (B : RoundStep n) : ℕ :=
  2 * (8 * (n + numInstr B.circ) + 2) + 6

theorem controlledCombinationWords_size_le {n : ℕ} (B : RoundStep n) (p r : ParityLabel 9)
    (wire : Fin n) (h : 0 < B.outW.length) (j : Fin 8) :
    numInstr (controlledCombinationWords B p r wire h j) ≤ controlledCombinationGateCap B := by
  have ha := smallAnswerWord_numInstr_le B (.small (.small (.parity p))) h
  have hb := smallAnswerWord_numInstr_le B (.small (.small (.parity r))) h
  have hc := smallAnswerWord_numInstr_le B (.small (.small (.conjugate p r))) h
  have hz := smallAnswerWord_numInstr_le B (.small (.small .auxiliaryZ)) h
  have hn : numInstr (nativeNegation wire) = 6 := rfl
  have hAdd (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hi : numInstr ([] : Layered n) = 0 := rfl
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change numInstr (smallAnswerWord B (.small (.small (.conjugate p r))) h) ≤ _
    unfold controlledCombinationGateCap
    omega
  · change numInstr (smallAnswerWord B (.small (.small (.conjugate p r))) h) ≤ _
    unfold controlledCombinationGateCap
    omega
  · change numInstr (smallAnswerWord B (.small (.small (.parity p))) h ++ nativeNegation wire) ≤ _
    rw [hAdd, hn]
    unfold controlledCombinationGateCap
    omega
  · change numInstr ((smallAnswerWord B (.small (.small .auxiliaryZ)) h ++
      smallAnswerWord B (.small (.small (.parity p))) h) ++ nativeNegation wire) ≤ _
    rw [hAdd, hAdd, hn]
    unfold controlledCombinationGateCap
    omega
  · change numInstr (smallAnswerWord B (.small (.small (.parity r))) h ++ nativeNegation wire) ≤ _
    rw [hAdd, hn]
    unfold controlledCombinationGateCap
    omega
  · change numInstr (smallAnswerWord B (.small (.small .auxiliaryZ)) h ++
      smallAnswerWord B (.small (.small (.parity r))) h) ≤ _
    rw [hAdd]
    unfold controlledCombinationGateCap
    omega
  · change numInstr ([] : Layered n) ≤ _
    rw [hi]
    exact Nat.zero_le _
  · change numInstr (nativeNegation wire) ≤ _
    rw [hn]
    unfold controlledCombinationGateCap
    omega

theorem controlledCombinationWords_run {n : ℕ} (B : RoundStep n) (p r : ParityLabel 9)
    (wire : Fin n) (h : 0 < B.outW.length) (ψ : QState n) :
    (∑ j, runLayered (controlledCombinationWords B p r wire h j) ψ) =
      ((2 : ℂ) • controlledComparisonMatrix B p r) *ᵥ ψ := by
  let A := smallAnswerMatrix B (.small (.small (.parity p)))
  let D := smallAnswerMatrix B (.small (.small (.parity r)))
  let C := smallAnswerMatrix B (.small (.small (.conjugate p r)))
  let Z := smallAnswerMatrix B (.small (.small .auxiliaryZ))
  have hAppend (u v : Layered n) (z : QState n) : runLayered (u ++ v) z = runLayered v (runLayered u z) :=
    List.foldl_append
  have hMatrix :
      (2 : ℂ) • controlledComparisonMatrix B p r = C + C - A - A * Z - D + D * Z := by
    change (2 : ℂ) • (C - (A * controlProjection Z false + D * controlProjection Z true)) = _
    simp only [controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg]
    module
  rw [hMatrix]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, controlledCombinationWords, Matrix.cons_val_zero, Matrix.cons_val_succ,
    hAppend, smallAnswerWord_run, nativeNegation_run, Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec]
  change C *ᵥ ψ + (C *ᵥ ψ + (-(A *ᵥ ψ) + (-((A * Z) *ᵥ ψ) +
    (-(D *ᵥ ψ) + ((D * Z) *ᵥ ψ + (ψ + (-ψ + 0))))))) = _
  abel

theorem sourceQuestionError_two_smul {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (D : Matrix (Qubits n) (Qubits n) ℂ) :
    sourceQuestionError S κ L first prep q ((2 : ℂ) • D) = 4 * sourceQuestionError S κ L first prep q D := by
  have h (v : QState n) : bornWeight ((2 : ℂ) • v) = 4 * bornWeight v := by
    have hReal : Complex.ofReal (Real.sqrt 4) = 2 := by norm_num
    rw [← hReal, bornWeight_scaleSqrt 4 (by norm_num)]
  simp only [sourceQuestionError, Matrix.smul_mulVec, h, Finset.mul_sum]

/-- The exact eight-word experiment hides the controlled-observable defect
between any two framed source questions. -/
theorem controlledComparison_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (p r : ParityLabel 9) (wire : Fin n) (hOut : 0 < B.outW.length)
    (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3) (η : ℝ)
    (hHide : SourceCombinationHiding S κ L first prep 3 (controlledCombinationGateCap B) η) :
    |sourceQuestionError S κ L first prep (q false) (controlledComparisonMatrix B p r) -
      sourceQuestionError S κ L first prep (q true) (controlledComparisonMatrix B p r)| ≤ 16 * η := by
  let words := controlledCombinationWords B p r wire hOut ∘ bitsEquivFin 3
  have hRun (ψ : QState n) : (∑ j, runLayered (words j) ψ) =
      ((2 : ℂ) • controlledComparisonMatrix B p r) *ᵥ ψ :=
    ((bitsEquivFin 3).sum_comp (fun j => runLayered (controlledCombinationWords B p r wire hOut j) ψ)).trans
      (controlledCombinationWords_run B p r wire hOut ψ)
  have h := sourceError_combination_hiding S κ L first prep words (controlledCombinationGateCap B) _ hRun
    q hFit η (fun j => controlledCombinationWords_size_le B p r wire hOut (bitsEquivFin 3 j)) hHide
  rw [sourceQuestionError_two_smul, sourceQuestionError_two_smul, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
  norm_num at h
  linarith

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestBellScores


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

theorem nativePair_mass (A B : Layered secondBodyWidth) :
    let U := nativeSeedMatrix basisBodyFit A
    let V := nativeSeedMatrix basisBodyFit B
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U V y x‖ ^ 2 = 1 := by
  dsimp only
  rw [Finset.sum_comm, eprOutput_born, nativeSeedMatrix_isometry, nativeSeedMatrix_isometry, Matrix.one_mul,
    eprScale11_norm, Matrix.trace_one]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

private def cvqcPrivate14_bellBit (s : Bool) (x : Qubits secondBodyWidth) (r : Fin 4) (b : Bool) : Bool :=
  x (bellEdgeBank fixedBasisLayout s (r, b))

private def cvqcPrivate14_basisBit (s : Bool) (a : Qubits 11) (r : Fin 4) (b : Bool) : Bool :=
  a (edge s r b)

private theorem cvqcPrivate14_fullReport_length (x : Qubits secondBodyWidth) : (bodyReport x).length = 9 :=
  List.length_ofFn

private theorem cvqcPrivate14_bellReport_bit (s : Bool) (x : Qubits secondBodyWidth) (h : bellCopied s x)
    (r : Fin 4) (b : Bool) : (bodyReport x).getD (b.toNat * 4 + r.val) false = cvqcPrivate14_bellBit s x r b := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have hLen : b.toNat * 4 + r.val < 9 := by cases b <;> simp <;> omega
  let j : Fin 9 := ⟨b.toNat * 4 + r.val, hLen⟩
  have he := congrFun h j
  unfold bodyReport
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hLen]
  change x (fixedBasisLayout.report j) = _
  change x (fixedBasisLayout.report j) = _ at he
  rw [he]
  cases b
  · have hj : j.val < 4 := by simp [j]
    have hR : (⟨j.val, hj⟩ : Fin 4) = r := Fin.ext (by simp [j])
    rw [bellRoute, dif_pos hj, hR]
    rfl
  · have hj : ¬ j.val < 4 := by change ¬4 + r.val < 4; omega
    have hj' : j.val < 8 := by change 4 + r.val < 8; omega
    rw [bellRoute, dif_neg hj, dif_pos hj']
    have hR : (⟨j.val - 4, by omega⟩ : Fin 4) = r := Fin.ext (by simp [j])
    rw [hR]
    rfl

private theorem cvqcPrivate14_basisReport_bit (s : Bool) (v : Qubits 11) (r : Fin 4) (b : Bool) :
    (bodyReport (basisOutcome v)).getD ((if b then (pairWire s r).2 else (pairWire s r).1).val) false =
      cvqcPrivate14_basisBit s v r b := by
  let j : Fin 9 := if b then (pairWire s r).2 else (pairWire s r).1
  rw [basisOutcome_report, List.getD_eq_getElem?_getD]
  change ((List.ofFn (fun i : Fin 9 => v (Fin.castLEEmb (by decide : 9 ≤ 11) i)))[j.val]?).getD false = _
  rw [List.getElem?_ofFn, dif_pos j.isLt]
  rfl

private theorem cvqcPrivate14_bellReport_prefix_bit (s : Bool) (x : Qubits secondBodyWidth) (h : bellCopied s x)
    (r : Fin 4) (b : Bool) :
    ((bodyReport x).take 8).getD (b.toNat * 4 + r.val) false = cvqcPrivate14_bellBit s x r b := by
  have hLt : b.toNat * 4 + r.val < 8 := by cases b <;> simp <;> omega
  rw [reportPrefix_getD _ _ _ hLt, cvqcPrivate14_bellReport_bit s x h]

private theorem cvqcPrivate14_question_answer_bell (s : Bool) : (Question.bell s : Question 9).answerBits = 8 := by
  cases s <;> decide

private theorem cvqcPrivate14_bellCount_eq (s : Bool) : bellCount 9 s = 4 := by cases s <;> decide

private theorem cvqcPrivate14_bellBasis_accept_of_edges (s component : Bool) (x : Qubits secondBodyWidth) (v : Qubits 11)
    (hc : bellCopied s x) (h : ∀ r : Fin 4, xor (cvqcPrivate14_basisBit s v r false) (cvqcPrivate14_basisBit s v r true) =
      cvqcPrivate14_bellBit s x r component) :
    (HNTest.bellBasis 9 s component).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = true := by
  let a := (bodyReport x).take 8
  let b := bodyReport (basisOutcome v)
  have hTake : b.take 9 = b := (List.take_eq_self_iff b).mpr (cvqcPrivate14_fullReport_length _).le
  have ha : a.length = 8 := by rw [List.length_take, cvqcPrivate14_fullReport_length]; rfl
  have hb : b.length = 9 := cvqcPrivate14_fullReport_length _
  unfold Trial.acceptsReport
  change (HNTest.bellBasis 9 s component).accepts ((bodyReport x).take (Question.bell s : Question 9).answerBits) (b.take 9) = true
  rw [cvqcPrivate14_question_answer_bell, hTake]
  unfold Trial.accepts
  change (decide (a.length = (Question.bell s : Question 9).answerBits ∧ b.length = 9) && _) = true
  rw [cvqcPrivate14_question_answer_bell, ha, hb]
  change decide (∀ j : Fin (bellCount 9 s), _) = true
  apply decide_eq_true
  intro j
  let r := Fin.cast (cvqcPrivate14_bellCount_eq s) j
  have h₀ : (pairWire s r).1 = (bellRows 9 s j).1 := rfl
  have h₁ : (pairWire s r).2 = (bellRows 9 s j).2 := rfl
  change xor (b.getD (bellRows 9 s j).1.val false) (b.getD (bellRows 9 s j).2.val false) =
    a.getD (component.toNat * bellCount 9 s + j.val) false
  rw [← h₀, ← h₁]
  have hR : j.val = r.val := rfl
  have hIdx : component.toNat * bellCount 9 s + j.val = component.toNat * 4 + r.val :=
    congrArg₂ (fun n i => component.toNat * n + i) (cvqcPrivate14_bellCount_eq s) hR
  rw [hIdx, cvqcPrivate14_bellReport_prefix_bit s x hc r component]
  exact (congrArg₂ xor (cvqcPrivate14_basisReport_bit s v r false) (cvqcPrivate14_basisReport_bit s v r true)).trans (h r)

private theorem cvqcPrivate14_sign_accept_of_edges (s mixed : Bool) (x : Qubits secondBodyWidth) (v : Qubits 11)
    (hc : bellCopied s x) (h : ∀ r : Fin 4, cvqcPrivate14_bellBit s x r true ≠ mixed →
      xor (cvqcPrivate14_basisBit s v r false) (cvqcPrivate14_basisBit s v r true) ≠ xor (cvqcPrivate14_bellBit s x r false) (cvqcPrivate14_bellBit s x r true)) :
    (signConsistency 9 s mixed).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = true := by
  let a := (bodyReport x).take 8
  let b := bodyReport (basisOutcome v)
  have hTake : b.take 9 = b := (List.take_eq_self_iff b).mpr (cvqcPrivate14_fullReport_length _).le
  have ha : a.length = 8 := by rw [List.length_take, cvqcPrivate14_fullReport_length]; rfl
  have hb : b.length = 9 := cvqcPrivate14_fullReport_length _
  unfold Trial.acceptsReport
  change (signConsistency 9 s mixed).accepts ((bodyReport x).take (Question.bell s : Question 9).answerBits) (b.take 9) = true
  rw [cvqcPrivate14_question_answer_bell, hTake]
  unfold Trial.accepts
  change (decide (a.length = (Question.bell s : Question 9).answerBits ∧ b.length = 9) && _) = true
  rw [cvqcPrivate14_question_answer_bell, ha, hb]
  change decide (∀ j : Fin (bellCount 9 s), _) = true
  apply decide_eq_true
  intro j
  let r := Fin.cast (cvqcPrivate14_bellCount_eq s) j
  have h₀ : (pairWire s r).1 = (bellRows 9 s j).1 := rfl
  have h₁ : (pairWire s r).2 = (bellRows 9 s j).2 := rfl
  change a.getD (true.toNat * bellCount 9 s + j.val) false ≠ mixed →
    xor (b.getD (bellRows 9 s j).1.val false) (b.getD (bellRows 9 s j).2.val false) ≠
      xor (a.getD (false.toNat * bellCount 9 s + j.val) false)
        (a.getD (true.toNat * bellCount 9 s + j.val) false)
  rw [← h₀, ← h₁]
  have hR : j.val = r.val := rfl
  have hIdx (flag : Bool) : flag.toNat * bellCount 9 s + j.val = flag.toNat * 4 + r.val :=
    congrArg₂ (fun n i => flag.toNat * n + i) (cvqcPrivate14_bellCount_eq s) hR
  rw [hIdx false, hIdx true, cvqcPrivate14_bellReport_prefix_bit s x hc r false, cvqcPrivate14_bellReport_prefix_bit s x hc r true]
  rw [show b.getD (pairWire s r).1.val false = _ from cvqcPrivate14_basisReport_bit s v r false,
    show b.getD (pairWire s r).2.val false = _ from cvqcPrivate14_basisReport_bit s v r true]
  exact h r

private theorem cvqcPrivate14_bell_trial_perfect (s : Bool) (b : Basis 9) (check : Str → Str → Bool)
    (h : (⟨.bell s, .basis b, check⟩ : Trial 9).WithinFrame)
    (hRule : ∀ x v, bellCopied s x →
      (⟨.bell s, .basis b, check⟩ : Trial 9).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false →
      ∃ r : Fin 4, bellPairOverlap (cvqcPrivate14_bellBit s x r false) (cvqcPrivate14_bellBit s x r true)
        (axes b (pairWire s r).1) (axes b (pairWire s r).2)
        (cvqcPrivate14_basisBit s v r false) (cvqcPrivate14_basisBit s v r true) = 0) :
    idealSourceTrialScore (⟨.bell s, .basis b, check⟩ : Trial 9) h = 1 := by
  let t : Trial 9 := ⟨.bell s, .basis b, check⟩
  let U := nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s)
  let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hz (x y : Qubits secondBodyWidth)
      (hFail : t.acceptsReport (bodyReport x) (bodyReport y) = false) :
      eprOutput c U V y x = 0 := by
    by_cases hy : y ∈ Set.range basisOutcome
    · obtain ⟨v, rfl⟩ := hy
      by_cases hc : bellCopied s x
      · obtain ⟨r, hr⟩ := hRule x v hc hFail
        exact bellBasis_overlap_zero s b x v r hr
      · rw [eprOutput_apply]
        have hh (i : Qubits 11) : U x i = 0 := bellSeed_uncopied s x i hc
        simp only [hh, star_zero, mul_zero, Finset.sum_const_zero]
    · rw [eprOutput_apply]
      have hh (i : Qubits 11) : V y i = 0 := basisSeed_outside b y i hy
      simp only [hh, zero_mul, Finset.sum_const_zero, mul_zero]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) = _
  rw [← nativePair_mass (bellCircuit fixedBasisLayout s) (basisCircuit fixedBasisLayout b)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos h]
  · rw [if_neg h, hz x y (Bool.eq_false_of_not_eq_true h), norm_zero, zero_pow (by decide)]

theorem idealBellBasis_perfect (s component : Bool) (h : (HNTest.bellBasis 9 s component).WithinFrame) :
    idealSourceTrialScore (HNTest.bellBasis 9 s component) h = 1 := by
  apply cvqcPrivate14_bell_trial_perfect
  intro x v hc hFail
  have hn : ¬∀ r : Fin 4, xor (cvqcPrivate14_basisBit s v r false) (cvqcPrivate14_basisBit s v r true) = cvqcPrivate14_bellBit s x r component := by
    intro h
    change (HNTest.bellBasis 9 s component).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false at hFail
    rw [cvqcPrivate14_bellBasis_accept_of_edges s component x v hc h] at hFail
    exact Bool.noConfusion hFail
  obtain ⟨r, hr⟩ := not_forall.mp hn
  refine ⟨r, ?_⟩
  cases component
  · exact bellPairOverlap_X_zero _ _ _ _ hr
  · exact bellPairOverlap_Z_zero _ _ _ _ hr

private theorem cvqcPrivate14_alternating_axes_pair (s : Bool) (r : Fin 4) :
    (alternatingGF 9 (pairWire s r).1, alternatingGF 9 (pairWire s r).2) =
      if s then (F, G) else (G, F) := by
  have h₀ : (pairWire s r).1.val % 2 = s.toNat := by
    change (s.toNat + 2 * r.val) % 2 = s.toNat
    cases s <;> simp
  have h₁ : (pairWire s r).2.val % 2 = (!s).toNat := by
    change (s.toNat + 2 * r.val + 1) % 2 = (!s).toNat
    cases s
    · change (0 + 2 * r.val + 1) % 2 = 1
      omega
    · change (1 + 2 * r.val + 1) % 2 = 0
      omega
  simp only [alternatingGF, h₀, h₁]
  cases s <;> rfl

theorem idealSignConsistency_perfect (s mixed : Bool) (h : (signConsistency 9 s mixed).WithinFrame) :
    idealSourceTrialScore (signConsistency 9 s mixed) h = 1 := by
  cases mixed
  · apply cvqcPrivate14_bell_trial_perfect
    intro x v hc hFail
    have hn : ¬∀ r : Fin 4, cvqcPrivate14_bellBit s x r true ≠ false →
        xor (cvqcPrivate14_basisBit s v r false) (cvqcPrivate14_basisBit s v r true) ≠ xor (cvqcPrivate14_bellBit s x r false) (cvqcPrivate14_bellBit s x r true) := by
      intro h
      change (signConsistency 9 s false).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false at hFail
      rw [cvqcPrivate14_sign_accept_of_edges s false x v hc h] at hFail
      exact Bool.noConfusion hFail
    push Not at hn
    obtain ⟨r, hr, hp⟩ := hn
    refine ⟨r, ?_⟩
    have hz := Bool.eq_true_of_not_eq_false hr
    rw [hz] at hp ⊢
    exact bellPairOverlap_GG_zero _ _ _ hp
  · apply cvqcPrivate14_bell_trial_perfect
    intro x v hc hFail
    have hn : ¬∀ r : Fin 4, cvqcPrivate14_bellBit s x r true ≠ true →
        xor (cvqcPrivate14_basisBit s v r false) (cvqcPrivate14_basisBit s v r true) ≠ xor (cvqcPrivate14_bellBit s x r false) (cvqcPrivate14_bellBit s x r true) := by
      intro h
      change (signConsistency 9 s true).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false at hFail
      rw [cvqcPrivate14_sign_accept_of_edges s true x v hc h] at hFail
      exact Bool.noConfusion hFail
    push Not at hn
    obtain ⟨r, hr, hp⟩ := hn
    refine ⟨r, ?_⟩
    have hz := Bool.eq_false_of_not_eq_true hr
    rw [hz, Bool.xor_false] at hp
    rw [hz]
    have hAxes := cvqcPrivate14_alternating_axes_pair s r
    cases s
    · have h₀ := congrArg Prod.fst hAxes
      have h₁ := congrArg Prod.snd hAxes
      change alternatingGF 9 (pairWire false r).1 = G at h₀
      change alternatingGF 9 (pairWire false r).2 = F at h₁
      change bellPairOverlap _ false (alternatingGF 9 (pairWire false r).1) (alternatingGF 9 (pairWire false r).2) _ _ = 0
      rw [h₀, h₁]
      exact bellPairOverlap_GF_zero _ _ _ hp
    · have h₀ := congrArg Prod.fst hAxes
      have h₁ := congrArg Prod.snd hAxes
      change alternatingGF 9 (pairWire true r).1 = F at h₀
      change alternatingGF 9 (pairWire true r).2 = G at h₁
      change bellPairOverlap _ false (alternatingGF 9 (pairWire true r).1) (alternatingGF 9 (pairWire true r).2) _ _ = 0
      rw [h₀, h₁]
      exact bellPairOverlap_FG_zero _ _ _ hp

theorem sourceTrial_bell_ideal (c : SourceTestCoins) (h : c.item = 1) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 := by
  have ht : sourceTrial c = HNTest.bellBasis 9 c.pairing c.component := by
    simp [sourceTrial, cliffordTrial, h]
  exact Eq.ndrec (motive := fun t => ∀ h : t.WithinFrame, idealSourceTrialScore t h = 1)
    (idealBellBasis_perfect c.pairing c.component) ht.symm (cliffordTrial_withinFrame c)

theorem sourceTrial_sign_ideal (c : SourceTestCoins) (h : c.item = 2) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 := by
  have ht : sourceTrial c = signConsistency 9 c.pairing c.component := by
    simp [sourceTrial, cliffordTrial, h]
  exact Eq.ndrec (motive := fun t => ∀ h : t.WithinFrame, idealSourceTrialScore t h = 1)
    (idealSignConsistency_perfect c.pairing c.component) ht.symm (cliffordTrial_withinFrame c)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestCHSHScore


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private def cvqcPrivate15_pairLabels (n : ℕ) : (Qubits n × Qubits n) ≃ (Fin n → Bool × Bool) where
  toFun ab j := (ab.1 j, ab.2 j)
  invFun f := (fun j => (f j).1, fun j => (f j).2)
  left_inv _ := rfl
  right_inv f := funext fun j => Prod.eta _

theorem product_filter_one {n : ℕ}
    (W : Fin n → Bool → Bool → ℝ) (i : Fin n) (p : Bool → Bool → Bool)
    (h : ∀ j, j ≠ i → (∑ b : Bool × Bool, W j b.1 b.2) = 1) :
    (∑ a : Qubits n, ∑ b : Qubits n, if p (a i) (b i) then
      ∏ j : Fin n, W j (a j) (b j) else 0) =
      ∑ b : Bool × Bool, if p b.1 b.2 then W i b.1 b.2 else 0 := by
  let T (j : Fin n) (r : Bool × Bool) : ℝ :=
    if j = i then if p r.1 r.2 then W j r.1 r.2 else 0 else W j r.1 r.2
  have hT (q : Qubits n × Qubits n) :
      (if p (q.1 i) (q.2 i) then ∏ j, W j (q.1 j) (q.2 j) else 0) =
        ∏ j, T j (cvqcPrivate15_pairLabels n q j) := by
    by_cases hi : p (q.1 i) (q.2 i) = true
    · rw [if_pos hi]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst j
        simp [T, cvqcPrivate15_pairLabels, hi]
      · simp [T, cvqcPrivate15_pairLabels, hj]
    · rw [if_neg hi]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [T, cvqcPrivate15_pairLabels, hi]
  rw [← Fintype.sum_prod_type (fun q : Qubits n × Qubits n =>
    if p (q.1 i) (q.2 i) then ∏ j, W j (q.1 j) (q.2 j) else 0)]
  calc
    _ = ∑ f : Fin n → Bool × Bool, ∏ j, T j (f j) :=
      Fintype.sum_equiv (cvqcPrivate15_pairLabels n) _ _ hT
    _ = ∏ j, ∑ b : Bool × Bool, T j b := (Fintype.prod_sum T).symm
    _ = ∑ b : Bool × Bool, T i b := by
      apply Finset.prod_eq_single i
      · intro j _ hj
        simpa only [T, if_neg hj] using h j hj
      · simp
    _ = _ := by simp [T]

private theorem cvqcPrivate15_chshOutcome_score (x y : Bool) (a b : Qubits 11) :
    (chsh 9 x y).acceptsReport (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) =
      (xor (a 0) (b 0) == (x && !y)) := by
  let q : Trial 9 := chsh 9 x y
  have ha : (bodyReport (basisOutcome a)).length = 9 := List.length_ofFn
  have hb : (bodyReport (basisOutcome b)).length = 9 := List.length_ofFn
  have hTakeA : (bodyReport (basisOutcome a)).take q.first.answerBits = bodyReport (basisOutcome a) :=
    (List.take_eq_self_iff _).mpr (by rw [ha]; exact le_rfl)
  have hTakeB : (bodyReport (basisOutcome b)).take q.second.answerBits = bodyReport (basisOutcome b) :=
    (List.take_eq_self_iff _).mpr (by rw [hb]; exact le_rfl)
  have hBit (u : Qubits 11) : (bodyReport (basisOutcome u)).getD 0 false = u 0 := by
    rw [basisOutcome_report, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rfl
  change q.accepts ((bodyReport (basisOutcome a)).take q.first.answerBits)
    ((bodyReport (basisOutcome b)).take q.second.answerBits) = _
  rw [hTakeA, hTakeB]
  have hShape : (bodyReport (basisOutcome a)).length = q.first.answerBits ∧
      (bodyReport (basisOutcome b)).length = q.second.answerBits := ⟨ha, hb⟩
  unfold Trial.accepts
  simp only [hShape]
  change (xor ((bodyReport (basisOutcome a)).getD 0 false) ((bodyReport (basisOutcome b)).getD 0 false) ==
    (x && !y)) = _
  rw [hBit, hBit]

/-- The actual fixed nine-report native responses attain the exact CHSH
completeness probability, including all spectators and both report clippers. -/
theorem idealSourceTrial_chsh (x y : Bool) (h : (chsh 9 x y).WithinFrame) :
    idealSourceTrialScore (chsh 9 x y) h = 1 / 2 + Real.sqrt 2 / 4 := by
  let u : Basis 9 := .pure (if x then X else Y)
  let v : Basis 9 := .pure (if y then G else F)
  let q : Trial 9 := chsh 9 x y
  let U := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout u)
  let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout v)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  change (∑ a : Qubits secondBodyWidth, ∑ b : Qubits secondBodyWidth,
    if q.acceptsReport (bodyReport a) (bodyReport b) then ‖eprOutput c U V b a‖ ^ 2 else 0) = _
  rw [basisPair_born u v q.acceptsReport]
  dsimp only [q]
  simp_rw [cvqcPrivate15_chshOutcome_score x y]
  have hPart (j : Fin 11) (_hj : j ≠ 0) :
      (∑ r : Bool × Bool, matrixEPRWeight (basisLocal u j) (basisLocal v j) r.1 r.2) = 1 :=
    matrixEPRWeight_normalized _ _ (basisLocal_unitary u j) (basisLocal_unitary v j)
  rw [product_filter_one (fun j => matrixEPRWeight (basisLocal u j) (basisLocal v j)) 0
    (fun a b => xor a b == (x && !y)) hPart]
  have hu : basisLocal u 0 = bobLocalMeasurement (if x then X else Y) := basisLocal_bank u 0
  have hv : basisLocal v 0 = bobLocalMeasurement (if y then G else F) := basisLocal_bank v 0
  rw [hu, hv]
  simp_rw [matrixEPRWeight_axes]
  rw [Fintype.sum_prod_type]
  simpa only [beq_iff_eq] using localChsh_win x y

theorem sourceTrial_chsh_ideal (c : SourceTestCoins) (h : c.item = 4) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 / 2 + Real.sqrt 2 / 4 := by
  have hTrial : sourceTrial c = chsh 9 c.pairing c.component := by
    simp [sourceTrial, cliffordTrial, h]
  exact Eq.ndrec (motive := fun q => ∀ h : q.WithinFrame,
    idealSourceTrialScore q h = 1 / 2 + Real.sqrt 2 / 4)
    (idealSourceTrial_chsh c.pairing c.component) hTrial.symm (cliffordTrial_withinFrame c)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNParityWithAuxiliaries


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

theorem replacePrefix {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (x : Qubits c) (y : Qubits a) :
    Steane.replaceBits (Fin.castLEEmb (hab.trans hbc)) x y ∘ Fin.castLEEmb hbc =
      Steane.replaceBits (Fin.castLEEmb hab) (x ∘ Fin.castLEEmb hbc) y := by
  funext j
  let e := Fin.castLEEmb hab
  let f := Fin.castLEEmb hbc
  let u := Fin.castLEEmb (hab.trans hbc)
  change Steane.replaceBits u x y (f j) = Steane.replaceBits e (x ∘ f) y j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    change Steane.replaceBits u x y (u i) = Steane.replaceBits e (x ∘ f) y (e i)
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · have hU : ¬∃ i, u i = f j := fun ⟨i, hi⟩ => hj ⟨i, f.injective hi⟩
    rw [Steane.replaceBits_outside _ _ _ _ hU, Steane.replaceBits_outside _ _ _ _ hj]
    rfl

private theorem cvqcPrivate16_castPrefix_outside {k n : ℕ} (h : k ≤ n) (j : Fin n) (hj : k ≤ j.val) :
    ¬∃ i, Fin.castLEEmb h i = j := by
  rintro ⟨i, he⟩
  have hval := congrArg Fin.val he
  change i.val = j.val at hval
  have hi := i.isLt
  omega

/-- A native word on an initial subregister preserves the auxiliary padding
and acts exactly on the originally seeded live register. -/
theorem runEmbedded_auxiliarySeed {r k n : ℕ} (hr : r ≤ k) (hk : k ≤ n)
    (C : Layered r) (ψ : QState k) :
    runLayered (Steane.embedCircuit (Fin.castLEEmb (hr.trans hk)) C) (auxiliarySeed hk ψ) =
      auxiliarySeed hk (runLayered (Steane.embedCircuit (Fin.castLEEmb hr) C) ψ) := by
  funext x
  let e := Fin.castLEEmb (hr.trans hk)
  let f := Fin.castLEEmb hk
  let u := Fin.castLEEmb hr
  let ok (x : Qubits n) := ∀ j : Fin n, k ≤ j.val → x j = false
  have hStay (y : Qubits r) : ok (Steane.replaceBits e x y) ↔ ok x := by
    have hOff (j : Fin n) (hj : k ≤ j.val) : Steane.replaceBits e x y j = x j :=
      Steane.replaceBits_outside _ _ _ _ (cvqcPrivate16_castPrefix_outside (hr.trans hk) j (hr.trans hj))
    exact ⟨fun h j hj => (hOff j hj).symm.trans (h j hj), fun h j hj => (hOff j hj).trans (h j hj)⟩
  have hRead : (x ∘ f) ∘ u = x ∘ e := rfl
  rw [Steane.runEmbedded_apply]
  change runLayered C (fun y => auxiliarySeed hk ψ (Steane.replaceBits e x y)) (x ∘ e) = _
  by_cases hx : ok x
  · have hInput : (fun y => auxiliarySeed hk ψ (Steane.replaceBits e x y)) =
        fun y => ψ (Steane.replaceBits u (x ∘ f) y) := by
      funext y
      exact (if_pos ((hStay y).mpr hx)).trans (congrArg ψ (replacePrefix hr hk x y))
    have hOut : auxiliarySeed hk (runLayered (Steane.embedCircuit u C) ψ) x =
        runLayered (Steane.embedCircuit u C) ψ (x ∘ f) := if_pos hx
    rw [hInput, hOut, Steane.runEmbedded_apply, hRead]
  · have hInput : (fun y => auxiliarySeed hk ψ (Steane.replaceBits e x y)) = 0 := by
      funext y
      exact if_neg (fun hy => hx ((hStay y).mp hy))
    have hOut : auxiliarySeed hk (runLayered (Steane.embedCircuit u C) ψ) x = 0 := if_neg hx
    rw [hInput, hOut]
    change runLayered C (fun _ => 0) _ = 0
    rw [Steane.runLayered_zero]

private def cvqcPrivate16_bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)

private def cvqcPrivate16_restEqual (a b : Qubits 11) : Prop :=
  ∀ j : Fin 11, 9 ≤ j.val → a j = b j

private theorem cvqcPrivate16_replaceBits_bank_eq (x i : Qubits 11) (y : Qubits 9) :
    Steane.replaceBits cvqcPrivate16_bankPrefix x y = i ↔ y = i ∘ cvqcPrivate16_bankPrefix ∧ cvqcPrivate16_restEqual x i := by
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · funext a
      exact (Steane.replaceBits_inside cvqcPrivate16_bankPrefix x y a).symm.trans (congrFun h (cvqcPrivate16_bankPrefix a))
    · exact (Steane.replaceBits_outside _ _ _ _ (cvqcPrivate16_castPrefix_outside _ _ hj)).symm.trans (congrFun h j)
  · rintro ⟨h, hRest⟩
    funext j
    by_cases hj : j.val < 9
    · let a : Fin 9 := ⟨j.val, hj⟩
      have he : cvqcPrivate16_bankPrefix a = j := Fin.ext rfl
      rw [← he, Steane.replaceBits_inside]
      exact congrFun h a
    · have hOff : ¬∃ a, cvqcPrivate16_bankPrefix a = j := cvqcPrivate16_castPrefix_outside (by decide : 9 ≤ 11) j (by omega)
      rw [Steane.replaceBits_outside _ _ _ _ hOff]
      exact hRest j (by omega)

/-- Word matrix on the live EPR input, carrying the untouched two auxiliary
bits through without changing their labels. -/
def parityWithAux (b : Basis 9) (mask : Qubits 9) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  Matrix.of fun x i => if cvqcPrivate16_restEqual x i then parityMatrix b mask (x ∘ cvqcPrivate16_bankPrefix) (i ∘ cvqcPrivate16_bankPrefix) else 0

theorem parityWithAux_native (b : Basis 9) (mask : Qubits 9) (x i : Qubits 11) :
    runLayered (Steane.embedCircuit cvqcPrivate16_bankPrefix [parityWord (b, mask)]) (Pi.single i 1) x =
      parityWithAux b mask x i := by
  rw [Steane.runEmbedded_apply]
  change runLayer (parityWord (b, mask)) (fun y =>
    (Pi.single i 1 : QState 11) (Steane.replaceBits cvqcPrivate16_bankPrefix x y)) (x ∘ cvqcPrivate16_bankPrefix) = _
  unfold parityWithAux
  rw [Matrix.of_apply]
  by_cases hR : cvqcPrivate16_restEqual x i
  · rw [if_pos hR]
    have hInput : (fun y => (Pi.single i 1 : QState 11) (Steane.replaceBits cvqcPrivate16_bankPrefix x y)) =
        Pi.single (i ∘ cvqcPrivate16_bankPrefix) 1 := by
      funext y
      by_cases hy : y = i ∘ cvqcPrivate16_bankPrefix
      · rw [(cvqcPrivate16_replaceBits_bank_eq x i y).mpr ⟨hy, hR⟩, hy]
        simp
      · rw [Pi.single_eq_of_ne hy]
        exact Pi.single_eq_of_ne (fun h => hy ((cvqcPrivate16_replaceBits_bank_eq x i y).mp h).1) 1
    rw [hInput]
    exact parityWord_tensor b mask (x ∘ cvqcPrivate16_bankPrefix) (i ∘ cvqcPrivate16_bankPrefix)
  · rw [if_neg hR]
    have hInput : (fun y => (Pi.single i 1 : QState 11) (Steane.replaceBits cvqcPrivate16_bankPrefix x y)) =
        fun _ => 0 := by
      funext y
      exact Pi.single_eq_of_ne (fun h => hR ((cvqcPrivate16_replaceBits_bank_eq x i y).mp h).2) 1
    rw [hInput]
    exact congrFun (Steane.runLayered_zero [parityWord (b, mask)]) (x ∘ cvqcPrivate16_bankPrefix)

theorem parityWithAux_hermitian (b : Basis 9) (mask : Qubits 9) :
    (parityWithAux b mask)ᴴ = parityWithAux b mask := by
  ext x y
  have he : cvqcPrivate16_restEqual x y ↔ cvqcPrivate16_restEqual y x := ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp only [Matrix.conjTranspose_apply, parityWithAux, Matrix.of_apply]
  by_cases h : cvqcPrivate16_restEqual x y
  · rw [if_pos h, if_pos (he.mp h)]
    exact congrFun (congrFun (parityMatrix_hermitian b mask) (x ∘ cvqcPrivate16_bankPrefix)) (y ∘ cvqcPrivate16_bankPrefix)
  · rw [if_neg h, if_neg (fun hh => h (he.mpr hh)), star_zero]

theorem parityWithAux_aux_ne (b : Basis 9) (m : Qubits 9) (x y : Qubits 11)
    (i : Fin 11) (hi : 9 ≤ i.val) (h : x i ≠ y i) : parityWithAux b m x y = 0 := by
  unfold parityWithAux
  rw [Matrix.of_apply, if_neg (fun hR => h (hR i hi))]

theorem parityWithAux_flip_aux (b : Basis 9) (m : Qubits 9) (x y : Qubits 11)
    (i : Fin 11) (hi : 9 ≤ i.val) :
    parityWithAux b m (Function.update x i (!x i)) (Function.update y i (!y i)) = parityWithAux b m x y := by
  let u := Function.update x i (!x i)
  let v := Function.update y i (!y i)
  have hRestrict (z : Qubits 11) : Function.update z i (!z i) ∘ cvqcPrivate16_bankPrefix = z ∘ cvqcPrivate16_bankPrefix := by
    funext j
    apply Function.update_of_ne
    intro h
    have hv := congrArg Fin.val h
    change j.val = i.val at hv
    have hj := j.isLt
    omega
  have hRest : cvqcPrivate16_restEqual u v ↔ cvqcPrivate16_restEqual x y := by
    have hPoint (j : Fin 11) : u j = v j ↔ x j = y j := by
      by_cases hj : j = i
      · subst j
        change Function.update x i (!x i) i = Function.update y i (!y i) i ↔ _
        simp only [Function.update_self]
        cases x i <;> cases y i <;> decide
      · change Function.update x i (!x i) j = Function.update y i (!y i) j ↔ _
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact ⟨fun h j hj => (hPoint j).mp (h j hj), fun h j hj => (hPoint j).mpr (h j hj)⟩
  unfold parityWithAux
  simp only [Matrix.of_apply, hRestrict]
  exact if_congr hRest rfl rfl

theorem parityWithAux_matrix_native (b : Basis 9) (m : Qubits 9) :
    nativeSeedMatrix (Nat.le_refl 11) (Steane.embedCircuit cvqcPrivate16_bankPrefix [parityWord (b, m)]) =
      parityWithAux b m := by
  ext x i
  rw [nativeSeedMatrix_apply, auxiliarySeed_single]
  have hi : auxiliaryBasis (Nat.le_refl 11) i = i := by
    funext j
    exact Steane.replaceBits_inside (Fin.castLEEmb (Nat.le_refl 11)) (fun _ => false) i j
  rw [hi]
  exact parityWithAux_native b m x i

theorem parityWithAux_run (b : Basis 9) (m : Qubits 9) (ψ : QState 11) :
    runLayered (Steane.embedCircuit cvqcPrivate16_bankPrefix [parityWord (b, m)]) ψ =
      parityWithAux b m *ᵥ ψ := by
  rw [← parityWithAux_matrix_native, nativeSeedMatrix_mulVec]
  have h : auxiliarySeed (Nat.le_refl 11) ψ = ψ := by
    funext x
    have hClean : ∀ j : Fin 11, 11 ≤ j.val → x j = false := by
      intro j hj
      exact False.elim ((Nat.not_le_of_lt j.isLt) hj)
    exact if_pos hClean
  rw [h]

def sourceAuxSplit : Qubits 11 ≃ Qubits 9 × Qubits 2 where
  toFun x := (x ∘ cvqcPrivate16_bankPrefix, fun j => x (Fin.natAdd 9 j))
  invFun p := @Fin.addCases 9 2 (fun _ => Bool) p.1 p.2
  left_inv x := by
    funext j
    exact Fin.addCases_castAdd_natAdd x j
  right_inv p := by
    apply Prod.ext
    · funext j
      exact @Fin.addCases_left 9 2 (fun _ => Bool) p.1 p.2 j
    · funext j
      exact @Fin.addCases_right 9 2 (fun _ => Bool) p.1 p.2 j

/-- Extend a source data operator by identity on the two live auxiliary bits. -/
def liftBankMatrix (P : Matrix (Qubits 9) (Qubits 9) ℂ) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  (P ⊗ₖ (1 : Matrix (Qubits 2) (Qubits 2) ℂ)).submatrix sourceAuxSplit sourceAuxSplit

theorem liftBankMatrix_mul (P Q : Matrix (Qubits 9) (Qubits 9) ℂ) :
    liftBankMatrix (P * Q) = liftBankMatrix P * liftBankMatrix Q := by
  rw [liftBankMatrix, liftBankMatrix, liftBankMatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

theorem liftBankMatrix_smul (u : ℂ) (P : Matrix (Qubits 9) (Qubits 9) ℂ) :
    liftBankMatrix (u • P) = u • liftBankMatrix P := by
  rw [liftBankMatrix, liftBankMatrix, Matrix.smul_kronecker]
  rfl

theorem parityWithAux_tensor (b : Basis 9) (m : Qubits 9) :
    parityWithAux b m = liftBankMatrix (parityMatrix b m) := by
  ext x y
  have hTail : cvqcPrivate16_restEqual x y ↔ (sourceAuxSplit x).2 = (sourceAuxSplit y).2 := by
    constructor
    · intro h
      funext j
      exact h _ (Nat.le_add_right _ _)
    · intro h j hj
      let t : Fin 2 := ⟨j.val - 9, by omega⟩
      have ht : Fin.natAdd 9 t = j := Fin.ext (by change 9 + (j.val - 9) = j.val; omega)
      rw [← ht]
      exact congrFun h t
  simp only [parityWithAux, Matrix.of_apply, liftBankMatrix, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : cvqcPrivate16_restEqual x y
  · rw [if_pos h, if_pos (hTail.mp h), mul_one]
    rfl
  · rw [if_neg h, if_neg (fun hh => h (hTail.mpr hh)), mul_zero]

private theorem cvqcPrivate16_basisSeed_factor (b : Basis 9) (v i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b) (basisOutcome v) i =
      if cvqcPrivate16_restEqual v i then bankRotation b (v ∘ cvqcPrivate16_bankPrefix) (i ∘ cvqcPrivate16_bankPrefix) else 0 := by
  rw [basisSeed_tensor, Fin.prod_univ_add (a := 9) (b := 2) (fun t : Fin 11 =>
    basisLocal b t (v t) (i t))]
  have hActive : (∏ t : Fin 9, basisLocal b (Fin.castAdd 2 t) (v (Fin.castAdd 2 t)) (i (Fin.castAdd 2 t))) =
      bankRotation b (v ∘ cvqcPrivate16_bankPrefix) (i ∘ cvqcPrivate16_bankPrefix) := by
    unfold bankRotation
    rw [Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro t _
    exact congrFun (congrFun (basisLocal_bank b t) _) _
  rw [hActive]
  by_cases hR : cvqcPrivate16_restEqual v i
  · rw [if_pos hR]
    have hIdle : (∏ t : Fin 2, basisLocal b (Fin.natAdd 9 t) (v (Fin.natAdd 9 t)) (i (Fin.natAdd 9 t))) = 1 := by
      apply Finset.prod_eq_one
      intro t _
      rw [basisLocal_tail, Matrix.one_apply, if_pos (hR (Fin.natAdd 9 t) (by simp))]
    rw [hIdle, mul_one]
  · rw [if_neg hR]
    unfold cvqcPrivate16_restEqual at hR
    push Not at hR
    obtain ⟨j, hj, he⟩ := hR
    let t : Fin 2 := ⟨j.val - 9, by omega⟩
    have ht : Fin.natAdd 9 t = j := Fin.ext (by change 9 + (j.val - 9) = j.val; omega)
    have hIdle : (∏ t : Fin 2, basisLocal b (Fin.natAdd 9 t) (v (Fin.natAdd 9 t)) (i (Fin.natAdd 9 t))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      rw [basisLocal_tail, ht]
      exact Matrix.one_apply_ne he
    rw [hIdle, mul_zero]

/-- The exact full native basis report diagonalizes the implemented
source parity, while preserving the two auxiliary coordinates. -/
theorem basisSeed_parity_measured (b : Basis 9) (mask : Qubits 9) (v i : Qubits 11) :
    let U := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)
    (∑ j, U (basisOutcome v) j * parityWithAux b mask j i) =
      answerSign (dotBits (v ∘ cvqcPrivate16_bankPrefix) mask) * U (basisOutcome v) i := by
  dsimp only
  simp_rw [cvqcPrivate16_basisSeed_factor b v]
  simp only [parityWithAux, Matrix.of_apply]
  by_cases hv : cvqcPrivate16_restEqual v i
  · rw [if_pos hv]
    let e : Qubits 9 ↪ Qubits 11 :=
      ⟨fun j => Steane.replaceBits cvqcPrivate16_bankPrefix v j, by
        intro a b he
        funext j
        have hh := congrFun he (cvqcPrivate16_bankPrefix j)
        change Steane.replaceBits cvqcPrivate16_bankPrefix v a (cvqcPrivate16_bankPrefix j) = Steane.replaceBits cvqcPrivate16_bankPrefix v b (cvqcPrivate16_bankPrefix j) at hh
        rwa [Steane.replaceBits_inside, Steane.replaceBits_inside] at hh⟩
    let f (j : Qubits 11) :=
      (if cvqcPrivate16_restEqual v j then bankRotation b (v ∘ cvqcPrivate16_bankPrefix) (j ∘ cvqcPrivate16_bankPrefix) else 0) *
        (if cvqcPrivate16_restEqual j i then parityMatrix b mask (j ∘ cvqcPrivate16_bankPrefix) (i ∘ cvqcPrivate16_bankPrefix) else 0)
    let image := Finset.univ.map e
    have hImage : (∑ j ∈ image, f j) = ∑ j, f j := by
      apply Finset.sum_subset (Finset.subset_univ image)
      intro j _ hj
      have hEq : ¬cvqcPrivate16_restEqual v j := by
        intro he
        apply hj
        refine Finset.mem_map.mpr ⟨j ∘ cvqcPrivate16_bankPrefix, Finset.mem_univ _, ?_⟩
        exact (cvqcPrivate16_replaceBits_bank_eq v j (j ∘ cvqcPrivate16_bankPrefix)).mpr ⟨rfl, he⟩
      unfold f
      rw [if_neg hEq, zero_mul]
    change (∑ j, f j) = _
    rw [← hImage, Finset.sum_map]
    have hTerm (j : Qubits 9) :
        f (e j) = bankRotation b (v ∘ cvqcPrivate16_bankPrefix) j * parityMatrix b mask j (i ∘ cvqcPrivate16_bankPrefix) := by
      have hj (t : Fin 11) (ht : 9 ≤ t.val) : e j t = v t :=
        Steane.replaceBits_outside _ _ _ _ (cvqcPrivate16_castPrefix_outside _ _ ht)
      have hRead : e j ∘ cvqcPrivate16_bankPrefix = j := funext (Steane.replaceBits_inside cvqcPrivate16_bankPrefix v j)
      have hf : cvqcPrivate16_restEqual v (e j) := fun t ht => (hj t ht).symm
      have hg : cvqcPrivate16_restEqual (e j) i := fun t ht => (hj t ht).trans (hv t ht)
      unfold f
      rw [if_pos hf, if_pos hg, hRead]
    simp_rw [hTerm]
    change (bankRotation b * parityMatrix b mask) (v ∘ cvqcPrivate16_bankPrefix) (i ∘ cvqcPrivate16_bankPrefix) = _
    rw [parityMatrix_measured, Matrix.diagonal_mul]
  · rw [if_neg hv, mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : cvqcPrivate16_restEqual v j
    · have hji : ¬cvqcPrivate16_restEqual j i := fun h => hv (fun t ht => (hj t ht).trans (h t ht))
      rw [if_neg hji, mul_zero]
    · rw [if_neg hj, zero_mul]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPauliPhaseAlgebra


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The phase operator squares to the central sign up to the three local
anticommutation defects. The YX defect has one right-hand Z insertion,
where the compiled switching comparison is used. -/
theorem pauliPhaseOperator_square_defect {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    let x := pauliBasisMatrix B X (coordinateMask j)
    let y := pauliBasisMatrix B Y (coordinateMask j)
    let z := pauliBasisMatrix B Z (coordinateMask j)
    let d := pauliPhaseOperator B j
    bornWeight ((d * d + 1) *ᵥ ψ) ≤ 4 * (
      bornWeight ((z * x + x * z) *ᵥ ψ) +
      bornWeight ((y * x + x * y) *ᵥ (z *ᵥ ψ)) +
      bornWeight ((y * z + z * y) *ᵥ ψ)) := by
  let x := pauliBasisMatrix B X (coordinateMask j)
  let y := pauliBasisMatrix B Y (coordinateMask j)
  let z := pauliBasisMatrix B Z (coordinateMask j)
  let d := pauliPhaseOperator B j
  let u := z * x + x * z
  let v := y * x + x * y
  let w := y * z + z * y
  change bornWeight ((d * d + 1) *ᵥ ψ) ≤
    4 * (bornWeight (u *ᵥ ψ) + bornWeight (v *ᵥ (z *ᵥ ψ)) + bornWeight (w *ᵥ ψ))
  have hd : dᴴ * d = 1 := pauliPhaseOperator_isometry B j
  have hd' : d * dᴴ = 1 := mul_eq_one_comm.mp hd
  have hAdj : dᴴ = x * (z * y) := by
    simp only [d, pauliPhaseOperator, Matrix.conjTranspose_mul, pauliBasisMatrix_selfadjoint, x, y, z]
  have hReverse : d + dᴴ = y * u - v * z + x * w := by
    rw [hAdj]
    change y * z * x + x * (z * y) = y * u - v * z + x * w
    simp only [u, v, w, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hSquare : (d * d + 1) *ᵥ ψ = d *ᵥ ((d + dᴴ) *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_add, hd']
  rw [hSquare, bornWeight_isometry d hd, hReverse, Matrix.add_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h := bornWeight_add_three_le (y *ᵥ (u *ᵥ ψ)) (-(v *ᵥ (z *ᵥ ψ))) (x *ᵥ (w *ᵥ ψ))
  have hNeg : bornWeight (-(v *ᵥ (z *ᵥ ψ))) = bornWeight (v *ᵥ (z *ᵥ ψ)) := by
    simp [bornWeight, Pi.neg_apply, norm_neg]
  rw [hNeg, bornWeight_isometry y (pauliBasisMatrix_isometry B Y _),
    bornWeight_isometry x (pauliBasisMatrix_isometry B X _)] at h
  simpa only [sub_eq_add_neg] using h

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationWords


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def conjugationWordMatrix {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) :
    List ConjugationObservable → Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | o :: os => smallAnswerMatrix B (o.question p) * conjugationWordMatrix B p os

def nativeConjugationWord {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) (h : 0 < B.outW.length) :
    List ConjugationObservable → Layered n
  | [] => []
  | o :: os => nativeConjugationWord B p h os ++ smallAnswerWord B (o.question p) h

theorem nativeConjugationWord_run {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) (h : 0 < B.outW.length)
    (os : List ConjugationObservable) (z : QState n) :
    runLayered (nativeConjugationWord B p h os) z = conjugationWordMatrix B p os *ᵥ z := by
  induction os with
  | nil => exact (Matrix.one_mulVec z).symm
  | cons o os ih =>
    change runLayered (nativeConjugationWord B p h os ++ smallAnswerWord B (o.question p) h) z = _
    rw [show runLayered (nativeConjugationWord B p h os ++ smallAnswerWord B (o.question p) h) z =
      runLayered (smallAnswerWord B (o.question p) h) (runLayered (nativeConjugationWord B p h os) z) from List.foldl_append,
      ih, smallAnswerWord_run, Matrix.mulVec_mulVec]
    rfl

theorem nativeConjugationWord_size_le {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) (h : 0 < B.outW.length)
    (os : List ConjugationObservable) : numInstr (nativeConjugationWord B p h os) ≤
      os.length * (8 * (n + numInstr B.circ) + 2) := by
  induction os with
  | nil => exact Nat.zero_le _
  | cons o os ih =>
    have ho := smallAnswerWord_numInstr_le B (o.question p) h
    have hAppend (u v : Layered n) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
    change numInstr (nativeConjugationWord B p h os ++ smallAnswerWord B (o.question p) h) ≤
      (os.length + 1) * (8 * (n + numInstr B.circ) + 2)
    rw [hAppend, Nat.add_mul, one_mul]
    exact Nat.add_le_add ih ho

def conjugationGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  largeParityGateBudget B + 8 * (8 * (n + numInstr B.circ) + 2) + 6

theorem conjugation_product_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (conjugationGateBudget B) η)
    (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (u v : List ConjugationObservable) (hLen : u.length + v.length ≤ 6)
    (o : ConjugationObservable) :
    let p := sourceConjugationLabels relation a b
    let D := conjugationWordMatrix B p u - conjugationWordMatrix B p v
    let U := smallAnswerMatrix B (o.question p)
    let E := sourceQuestionError S κ L first prep q
    E (D * U) ≤ 2 * E D + 32 * sourceLocalLoss bits ε η + 12 * η := by
  let p := sourceConjugationLabels relation a b
  let U := nativeConjugationWord B p hOut u
  let V := nativeConjugationWord B p hOut v
  let D := conjugationWordMatrix B p u - conjugationWordMatrix B p v
  have hRun (z : QState n) : runLayered U z - runLayered V z = D *ᵥ z := by
    simp only [U, V, D, nativeConjugationWord_run, Matrix.sub_mulVec]
  have hCap : numInstr U + numInstr V + 2 * numInstr (smallAnswerWord B (o.question p) hOut) ≤ conjugationGateBudget B := by
    have hu : numInstr U ≤ u.length * (8 * (n + numInstr B.circ) + 2) := nativeConjugationWord_size_le _ _ _ _
    have hv : numInstr V ≤ v.length * (8 * (n + numInstr B.circ) + 2) := nativeConjugationWord_size_le _ _ _ _
    have ho := smallAnswerWord_numInstr_le B (o.question p) hOut
    have hSum := Nat.mul_le_mul_right (8 * (n + numInstr B.circ) + 2) hLen
    rw [Nat.add_mul] at hSum
    unfold conjugationGateBudget
    omega
  exact conjugationDifference_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hOut q hFit relation a b o
    (conjugationGateBudget B) U V D hRun hCap hHide

theorem controlledComparison_insert_productX_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) :
    let p := sourceConjugationLabels relation a b
    let D := controlledComparisonMatrix B p.1 p.2.1
    let U := smallAnswerMatrix B (ConjugationObservable.productX.question p)
    let E := sourceQuestionError S κ L first prep q
    E (D * U) ≤ 2 * E D + 128 * sourceLocalLoss bits ε η + 48 * η := by
  let p := sourceConjugationLabels relation a b
  let U := smallAnswerMatrix B (ConjugationObservable.productX.question p)
  let D := controlledComparisonMatrix B p.1 p.2.1
  let w := controlledCombinationWords B p.1 p.2.1 wire hOut ∘ bitsEquivFin 3
  have hRun (ψ : QState n) : (∑ j, runLayered (w j) ψ) = ((2 : ℂ) • D) *ᵥ ψ :=
    ((bitsEquivFin 3).sum_comp (fun j => runLayered (controlledCombinationWords B p.1 p.2.1 wire hOut j) ψ)).trans
      (controlledCombinationWords_run B p.1 p.2.1 wire hOut ψ)
  have hCap (j : Qubits 3) : numInstr (smallAnswerWord B (ConjugationObservable.productX.question p) hOut) +
      numInstr (w j) ≤ conjugationGateBudget B := by
    have hu := smallAnswerWord_numInstr_le B (ConjugationObservable.productX.question p) hOut
    have hw : numInstr (w j) ≤ controlledCombinationGateCap B :=
      controlledCombinationWords_size_le B p.1 p.2.1 wire hOut (bitsEquivFin 3 j)
    unfold controlledCombinationGateCap at hw
    unfold conjugationGateBudget
    omega
  have hs := (conjugationCombination_switch_of_score S κ L bits first B prep decode ε η hChsh hScore hOut q hFit relation a b
    .productX (conjugationGateBudget B) w ((2 : ℂ) • D) hRun hCap hHide).1
  change sourceQuestionError S κ L first prep q (((2 : ℂ) • D) * U) ≤ _ at hs
  rw [Matrix.smul_mul, sourceQuestionError_two_smul, sourceQuestionError_two_smul] at hs
  norm_num at hs
  linarith only [hs]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestSmallLarge


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate19_bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)
private abbrev cvqcPrivate19_dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

abbrev parityProbe : ControlledWordLayout observableWidth secondBodyWidth := secondLayout.slot 0

def parityLabel (w : Basis 9) (m : Qubits 9) : Observable 9 := .small (.parity (w, m))

theorem probe_for_parity (w : Basis 9) (m : Qubits 9)
    (h : (Question.small (parityLabel w m)).answerBits ≤ 9) :
    questionCircuit secondLayout (.small (parityLabel w m)) h =
      wordMeasurement parityProbe (observableWord (parityLabel w m)) := by
  simp [questionCircuit, jointCircuit, List.finRange_succ, List.finRange_zero]

private theorem cvqcPrivate19_parity_word_placement (w : Basis 9) (m : Qubits 9) :
    [(observableWord (parityLabel w m)).map (Steane.embedInstr parityProbe.data)] =
      Steane.embedCircuit (Fin.castLEEmb (by decide : 9 ≤ secondBodyWidth)) [parityWord (w, m)] := by
  unfold Steane.embedCircuit
  change [(List.map (Steane.embedInstr sourceData) (parityWord (w, m))).map (Steane.embedInstr parityProbe.data)] =
    [(parityWord (w, m)).map (Steane.embedInstr (Fin.castLEEmb (by decide : 9 ≤ secondBodyWidth)))]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

theorem placed_parity_coefficient (w : Basis 9) (m : Qubits 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit [(observableWord (parityLabel w m)).map (Steane.embedInstr parityProbe.data)] x i =
      auxiliarySeed basisBodyFit (fun y => parityWithAux w m y i) x := by
  rw [cvqcPrivate19_parity_word_placement, nativeSeedMatrix_apply]
  rw [runEmbedded_auxiliarySeed (by decide : 9 ≤ 11) basisBodyFit]
  congr 1
  funext y
  exact parityWithAux_native w m y i

private theorem cvqcPrivate19_basisParity_overlap_measured (w : Basis 9) (m : Qubits 9) (c : ℂ)
    (v : Qubits 11) (x : Qubits secondBodyWidth) :
    let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout w)
    let U := nativeSeedMatrix basisBodyFit [(observableWord (parityLabel w m)).map (Steane.embedInstr parityProbe.data)]
    eprOutput c U V (basisOutcome v) x =
      answerSign (dotBits (v ∘ cvqcPrivate19_bankPrefix) m) *
        eprOutput c (nativeSeedMatrix basisBodyFit []) V (basisOutcome v) x := by
  dsimp only
  rw [eprOutput_apply, eprOutput_apply]
  let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout w)
  let o := basisOutcome v
  let a := x ∘ cvqcPrivate19_dataPrefix
  have hInit (i : Qubits 11) :
      nativeSeedMatrix basisBodyFit [] x i = auxiliarySeed basisBodyFit (Pi.single i 1) x :=
    nativeSeedMatrix_apply basisBodyFit [] x i
  simp_rw [placed_parity_coefficient w m x, hInit]
  unfold auxiliarySeed
  by_cases hClean : ∀ j : Fin secondBodyWidth, 11 ≤ j.val → x j = false
  · have hHermitian (i : Qubits 11) : star (parityWithAux w m a i) = parityWithAux w m i a :=
      congrFun (congrFun (parityWithAux_hermitian w m) i) a
    have hDelta (i : Qubits 11) : star ((Pi.single i 1 : QState 11) a) = if a = i then 1 else 0 := by
      by_cases he : a = i
      · subst i
        simp
      · simp [he, Pi.single]
    simp only [if_pos hClean]
    change c * (∑ i, V o i * star (parityWithAux w m a i)) =
      answerSign (dotBits (v ∘ cvqcPrivate19_bankPrefix) m) * (c * ∑ i, V o i * star ((Pi.single i 1 : QState 11) a))
    simp_rw [hHermitian, hDelta, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [basisSeed_parity_measured w m v a]
    change c * (answerSign (dotBits (v ∘ cvqcPrivate19_bankPrefix) m) * V o a) =
      answerSign (dotBits (v ∘ cvqcPrivate19_bankPrefix) m) * (c * V o a)
    ring
  · simp only [if_neg hClean, star_zero, mul_zero, Finset.sum_const_zero]

private theorem cvqcPrivate19_smallLarge_score_rule (w : Basis 9) (m : Qubits 9)
    (x : Qubits secondBodyWidth) (v : Qubits 11) :
    (smallLarge w m).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = true ↔
      x parityProbe.control = dotBits (v ∘ cvqcPrivate19_bankPrefix) m := by
  let a := bodyReport x
  let b := bodyReport (basisOutcome v)
  have hA : a.length = 9 := List.length_ofFn
  have hB : b.length = 9 := List.length_ofFn
  have hBTake : b.take 9 = b := (List.take_eq_self_iff b).mpr hB.le
  have hARead : a.getD 0 false = x parityProbe.control := by
    change (List.ofFn (x ∘ secondLayout.report)).getD 0 false = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rfl
  have hBRead : (fun i : Fin 9 => b.getD i.val false) = v ∘ cvqcPrivate19_bankPrefix := by
    funext i
    change (bodyReport (basisOutcome v)).getD i.val false = _
    rw [basisOutcome_report, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
    rfl
  change (smallLarge w m).accepts (a.take 1) (b.take 9) = true ↔ _
  rw [hBTake]
  have hLength : (a.take 1).length = 1 := by rw [List.length_take, hA]; rfl
  change ((decide ((a.take 1).length = 1 ∧ b.length = 9)) &&
    ((a.take 1).getD 0 false == dotBits (fun i => b.getD i.val false) m)) = true ↔ _
  rw [hLength, hB]
  change ((a.take 1).getD 0 false == dotBits (fun i => b.getD i.val false) m) = true ↔ _
  rw [reportPrefix_getD _ _ _ (by decide : 0 < 1), hARead, hBRead, beq_iff_eq]

private theorem cvqcPrivate19_parity_probe_reject_zero (w : Basis 9) (m : Qubits 9) (c : ℂ)
    (x : Qubits secondBodyWidth) (v : Qubits 11)
    (h : (smallLarge w m).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false) :
    let U := nativeSeedMatrix basisBodyFit (wordMeasurement parityProbe (observableWord (parityLabel w m)))
    let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout w)
    eprOutput c U V (basisOutcome v) x = 0 := by
  dsimp only
  rw [wordMeasurement_eprOutput basisBodyFit parityProbe (by decide) (by decide)]
  cases hs : x parityProbe.scratch
  · simp only [Bool.false_eq_true, if_false, cvqcPrivate19_basisParity_overlap_measured w m c]
    have he : x parityProbe.control ≠ dotBits (v ∘ cvqcPrivate19_bankPrefix) m := by
      intro he
      have ht := (cvqcPrivate19_smallLarge_score_rule w m x v).mpr he
      rw [h] at ht
      exact Bool.noConfusion ht
    let u := x parityProbe.control
    let v₀ := dotBits (v ∘ cvqcPrivate19_bankPrefix) m
    have hSign (p q : Bool) (hne : p ≠ q) : answerSign p * answerSign q = -1 := by
      cases p <;> cases q <;> simp_all [answerSign]
    let e := eprOutput c (nativeSeedMatrix basisBodyFit [])
      (nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout w)) (basisOutcome v)
      (Function.update x parityProbe.control false)
    change (e + answerSign u * (answerSign v₀ * e)) / 2 = _
    rw [← mul_assoc, hSign u v₀ he]
    ring
  · rfl

/-- The exact native parity probe always agrees with the parity computed by
the verifier from the second full basis report. -/
theorem idealSmallLarge_perfect (w : Basis 9) (m : Qubits 9) (h : (smallLarge w m).WithinFrame) :
    idealSourceTrialScore (smallLarge w m) h = 1 := by
  let A := wordMeasurement parityProbe (observableWord (parityLabel w m))
  let B := basisCircuit fixedBasisLayout w
  let U := nativeSeedMatrix basisBodyFit A
  let V := nativeSeedMatrix basisBodyFit B
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have ha : questionCircuit secondLayout (smallLarge w m).first (secondQuestion_fits _ h.1).1 = A :=
    probe_for_parity w m _
  unfold idealSourceTrialScore
  rw [ha, ← nativePair_mass A B]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if (smallLarge w m).acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U V y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : (smallLarge w m).acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U V y x = 0 := by
      by_cases hy : y ∈ Set.range basisOutcome
      · obtain ⟨v, rfl⟩ := hy
        exact cvqcPrivate19_parity_probe_reject_zero w m c x v (Bool.eq_false_of_not_eq_true hAccept)
      · rw [eprOutput_apply]
        have he (i : Qubits 11) : V y i = 0 := basisSeed_outside w y i hy
        simp only [he, zero_mul, Finset.sum_const_zero, mul_zero]
    simp [hz]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNLargeParityProducts


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

abbrev ParityFactor := Axis × Qubits 9

/-- Multiply the actual large-response matrices in the specified order. -/
noncomputable def largeParityProduct {n : ℕ} (B : RoundStep n) :
    List ParityFactor → Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | (W, a) :: xs => pauliBasisMatrix B W a * largeParityProduct B xs

/-- Chronological native word for a product of large-response matrices. -/
def largeParityProductWord {n : ℕ} (B : RoundStep n) : List ParityFactor → Layered n
  | [] => []
  | (W, a) :: xs => largeParityProductWord B xs ++ pauliBasisWord B W a

theorem largeParityProductWord_run {n : ℕ} (B : RoundStep n) (xs : List ParityFactor) (ψ : QState n) :
    runLayered (largeParityProductWord B xs) ψ = largeParityProduct B xs *ᵥ ψ := by
  induction xs with
  | nil => simp [largeParityProductWord, runLayered, largeParityProduct]
  | cons x xs ih =>
    rcases x with ⟨W, a⟩
    simp only [largeParityProductWord, show ∀ u v : Layered n, runLayered (u ++ v) ψ = runLayered v (runLayered u ψ)
      from fun _ _ => List.foldl_append, ih, pauliBasisWord_run, Matrix.mulVec_mulVec, largeParityProduct]

def parityFactorBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  8 * (n + numInstr B.circ) + 2 * B.outW.length

theorem largeParityProductWord_numInstr_le {n : ℕ} (B : RoundStep n) (xs : List ParityFactor) :
    numInstr (largeParityProductWord B xs) ≤ xs.length * parityFactorBudget B := by
  induction xs with
  | nil => simp [largeParityProductWord, numInstr]
  | cons x xs ih =>
    rcases x with ⟨W, a⟩
    have h : numInstr (pauliBasisWord B W a) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    simp only [largeParityProductWord, List.length_cons, Nat.succ_mul,
      show ∀ u v : Layered n, numInstr (u ++ v) = numInstr u + numInstr v from by simp [numInstr]]
    omega

/-- Right insertion of the actual large-report reflection uses the matching
pure-basis marginal of the original sampled test. -/
theorem largeParity_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i : Fin 3) (a : Qubits 9)
    (u v : Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ ψ, runLayered u ψ - runLayered v ψ = D *ᵥ ψ)
    (hSize : numInstr u + numInstr v + 2 * numInstr (pauliBasisWord B (sourceAxes group i) a) ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    E (D * pauliBasisMatrix B (sourceAxes group i) a) ≤ 2 * E D + 32 * sourceLocalLoss bits ε η + 12 * η := by
  let W := sourceAxes group i
  let Q : Question 9 := .basis (.pure W)
  let T := wrapConsistency (smallLarge (.pure W) a) true true
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hItem, hTrial⟩ :=
      sourceTrial_smallLarge (sampleSourceCoins 0 (fun j => j.elim0)) group i a true true
    exact ⟨coins, by rw [hItem]; decide, hTrial⟩
  let expected (record : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun j => (decodedLabel S κ L ℓ record (Q.fixedCode ℓ) decode).getD j.val false) a
  have hm := (pureParity_marginal_loss S κ L first B prep decode W a hOut).trans hLoss
  exact sourceQuestionError_native_switching S κ L first B prep u v D hD
    q Q hFit (by change 0 ≤ 3; decide) Q.code (reportMask a) gates δ η expected hm hSize hHide

private theorem cvqcPrivate20_signedProductWord_run {n : ℕ} (B : RoundStep n) (wire : Fin n)
    (xs : List ParityFactor) (sign : Bool) (ψ : QState n) :
    runLayered (largeParityProductWord B xs ++ if sign then nativeNegation wire else []) ψ =
      (answerSign sign • largeParityProduct B xs) *ᵥ ψ := by
  rw [show ∀ u v : Layered n, runLayered (u ++ v) ψ = runLayered v (runLayered u ψ)
      from fun _ _ => List.foldl_append, largeParityProductWord_run, Matrix.smul_mulVec]
  cases sign
  · simp [answerSign, runLayered]
  · simp [answerSign, nativeNegation_run]

/-- A signed difference of native parity products admits two successive
right insertions without changing the underlying comparison circuit. -/
theorem largeParity_products_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (xs ys : List ParityFactor) (sign : Bool) (group₁ group₂ : Bool) (i₁ i₂ : Fin 3)
    (a₁ a₂ : Qubits 9) (hSize : (xs.length + ys.length + 4) * parityFactorBudget B + 6 ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    let D := largeParityProduct B xs - answerSign sign • largeParityProduct B ys
    let A := pauliBasisMatrix B (sourceAxes group₁ i₁) a₁
    let C := pauliBasisMatrix B (sourceAxes group₂ i₂) a₂
    let δ := sourceLocalLoss bits ε η
    E (D * A) ≤ 2 * E D + 32 * δ + 12 * η ∧
      E (D * A * C) ≤ 4 * E D + 96 * δ + 36 * η := by
  let E := sourceQuestionError S κ L first prep q
  let D := largeParityProduct B xs - answerSign sign • largeParityProduct B ys
  let A := pauliBasisMatrix B (sourceAxes group₁ i₁) a₁
  let C := pauliBasisMatrix B (sourceAxes group₂ i₂) a₂
  let δ := sourceLocalLoss bits ε η
  let u := largeParityProductWord B xs
  let v := largeParityProductWord B ys ++ if sign then nativeNegation wire else []
  let w := pauliBasisWord B (sourceAxes group₁ i₁) a₁
  let w' := pauliBasisWord B (sourceAxes group₂ i₂) a₂
  have hD (ψ : QState n) : runLayered u ψ - runLayered v ψ = D *ᵥ ψ := by
    simp only [u, v, D, largeParityProductWord_run, cvqcPrivate20_signedProductWord_run, Matrix.sub_mulVec]
  have hApp (p r : Layered n) (ψ : QState n) :
      runLayered (p ++ r) ψ = runLayered r (runLayered p ψ) := List.foldl_append
  have hDA (ψ : QState n) : runLayered (w ++ u) ψ - runLayered (w ++ v) ψ = (D * A) *ᵥ ψ := by
    simp only [hApp, w, pauliBasisWord_run, hD, Matrix.mulVec_mulVec, A]
  have hu : numInstr u ≤ xs.length * parityFactorBudget B := largeParityProductWord_numInstr_le _ _
  have hv : numInstr v ≤ ys.length * parityFactorBudget B + 6 := by
    have hn : numInstr (if sign then nativeNegation wire else []) ≤ 6 := by
      cases sign <;> simp [numInstr, nativeNegation]
    have hy := largeParityProductWord_numInstr_le B ys
    simp only [v, show ∀ a b : Layered n, numInstr (a ++ b) = numInstr a + numInstr b from by simp [numInstr]]
    omega
  have hw : numInstr w ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
  have hw' : numInstr w' ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
  have hSize₁ : numInstr u + numInstr v + 2 * numInstr w ≤ gates := by
    simp only [Nat.add_mul] at hSize
    omega
  have hSize₂ : numInstr (w ++ u) + numInstr (w ++ v) + 2 * numInstr w' ≤ gates := by
    simp only [Nat.add_mul] at hSize
    simp only [show ∀ a b : Layered n, numInstr (a ++ b) = numInstr a + numInstr b from by simp [numInstr]]
    omega
  have h₁ : E (D * A) ≤ 2 * E D + 32 * δ + 12 * η :=
    largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit
      group₁ i₁ a₁ u v D hD hSize₁
  have h₂ : E (D * A * C) ≤ 2 * E (D * A) + 32 * δ + 12 * η :=
    largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit
      group₂ i₂ a₂ (w ++ u) (w ++ v) (D * A) hDA hSize₂
  exact ⟨h₁, by linarith⟩

theorem sourceQuestionError_add_three_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (U V W : Matrix (Qubits n) (Qubits n) ℂ) :
    let E := sourceQuestionError S κ L first prep q
    E (U + V + W) ≤ 4 * (E U + E V + E W) := by
  dsimp only
  unfold sourceQuestionError
  simp only [Matrix.add_mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => bornWeight_add_three_le _ _ _

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeObservableMatrices


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate21_hFit : 11 ≤ observableWidth := by decide

private def cvqcPrivate21_cleanScratch (ψ : QState observableWidth) : Prop :=
  ∀ x, x conjugationScratch = true → ψ x = 0

private theorem cvqcPrivate21_clean_append (a b : List (Instr observableWidth))
    (ha : ∀ ψ, cvqcPrivate21_cleanScratch ψ → cvqcPrivate21_cleanScratch (runLayer a ψ))
    (hb : ∀ ψ, cvqcPrivate21_cleanScratch ψ → cvqcPrivate21_cleanScratch (runLayer b ψ)) (ψ : QState observableWidth)
    (h : cvqcPrivate21_cleanScratch ψ) : cvqcPrivate21_cleanScratch (runLayer (a ++ b) ψ) := by
  change cvqcPrivate21_cleanScratch (List.foldl (fun f g => g.apply f) ψ (a ++ b))
  rw [List.foldl_append]
  exact hb _ (ha _ h)

private theorem cvqcPrivate21_oneWire_clean (U : Matrix Bool Bool ℂ) (i : Fin observableWidth) (hi : conjugationScratch ≠ i)
    (ψ : QState observableWidth) (h : cvqcPrivate21_cleanScratch ψ) : cvqcPrivate21_cleanScratch (apply1 U i ψ) := by
  intro x hx
  unfold apply1
  apply Finset.sum_eq_zero
  intro s _
  rw [h, mul_zero]
  exact (Function.update_of_ne hi s x).trans hx

private theorem cvqcPrivate21_parity_clean (p : ParityLabel 9) (ψ : QState observableWidth) (h : cvqcPrivate21_cleanScratch ψ) :
    cvqcPrivate21_cleanScratch (parityAction p ψ) := by
  intro x hx
  change runLayered (Steane.embedCircuit sourceData [parityWord p]) ψ x = 0
  rw [Steane.runEmbedded_apply]
  have hz (y : Qubits 9) : ψ (Steane.replaceBits sourceData x y) = 0 := by
    apply h
    have hOff : ¬∃ i, sourceData i = conjugationScratch := fun ⟨i, he⟩ =>
      conjugationControl.scratchOffData i he.symm
    rw [Steane.replaceBits_outside _ _ _ _ hOff]
    exact hx
  simp_rw [hz]
  rw [Steane.runLayered_zero]

private theorem cvqcPrivate21_controlled_parity_clean (p : ParityLabel 9) (ψ : QState observableWidth) (h : cvqcPrivate21_cleanScratch ψ) :
    cvqcPrivate21_cleanScratch (runLayer ((conjugationControl.circuit (parityWord p)).flatten) ψ) := by
  rw [← runLayered_eq_runLayer_flatten]
  exact conjugationControl.clean (parityWord p) ψ h

private theorem cvqcPrivate21_xFlag_clean (ψ : QState observableWidth) (h : cvqcPrivate21_cleanScratch ψ) :
    cvqcPrivate21_cleanScratch ((Instr.x conjugationWire).apply ψ) :=
  cvqcPrivate21_oneWire_clean xMat conjugationWire (by decide) ψ h

private theorem cvqcPrivate21_squareX_clean (ψ : QState observableWidth) (h : cvqcPrivate21_cleanScratch ψ) :
    cvqcPrivate21_cleanScratch (runLayer [.x squareWire] ψ) :=
  cvqcPrivate21_oneWire_clean xMat squareWire (by decide) ψ h

private theorem cvqcPrivate21_twoPhase_clean (i : Fin observableWidth) (hi : conjugationScratch ≠ i)
    (ψ : QState observableWidth) (h : cvqcPrivate21_cleanScratch ψ) : cvqcPrivate21_cleanScratch (runLayer [.s i, .s i] ψ) :=
  cvqcPrivate21_oneWire_clean sMat i hi _ (cvqcPrivate21_oneWire_clean sMat i hi _ h)

private theorem cvqcPrivate21_smallWord_clean (q : Small 9) (ψ : QState observableWidth) (h : cvqcPrivate21_cleanScratch ψ) :
    cvqcPrivate21_cleanScratch (runLayer (smallWord q) ψ) := by
  cases q with
  | parity p => exact cvqcPrivate21_parity_clean p ψ h
  | productX p =>
    intro x hx
    rw [smallProductX_run]
    exact cvqcPrivate21_parity_clean p _ (cvqcPrivate21_xFlag_clean ψ h) x hx
  | auxiliaryX => exact cvqcPrivate21_xFlag_clean ψ h
  | auxiliaryZ => exact cvqcPrivate21_twoPhase_clean conjugationWire (by decide) ψ h
  | conjugate a b =>
    change cvqcPrivate21_cleanScratch (runLayer ([.x conjugationWire] ++ (conjugationControl.circuit (parityWord a)).flatten ++
      [.x conjugationWire] ++ (conjugationControl.circuit (parityWord b)).flatten) ψ)
    simp only [runLayer, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact cvqcPrivate21_controlled_parity_clean b _ (cvqcPrivate21_xFlag_clean _ (cvqcPrivate21_controlled_parity_clean a _ (cvqcPrivate21_xFlag_clean ψ h)))

private theorem cvqcPrivate21_squareWord_clean (a b : Small 9) (i j : Fin 3) (ψ : QState observableWidth) (h : cvqcPrivate21_cleanScratch ψ) :
    cvqcPrivate21_cleanScratch (runLayer (squareWord a b i j) ψ) := by
  have hZ : ∀ φ, cvqcPrivate21_cleanScratch φ → cvqcPrivate21_cleanScratch (runLayer [.s squareWire, .s squareWire] φ) :=
    cvqcPrivate21_twoPhase_clean squareWire (by decide)
  have hXA : ∀ φ, cvqcPrivate21_cleanScratch φ → cvqcPrivate21_cleanScratch (runLayer ([.x squareWire] ++ smallWord a) φ) :=
    cvqcPrivate21_clean_append _ _ cvqcPrivate21_squareX_clean (cvqcPrivate21_smallWord_clean a)
  have hXB : ∀ φ, cvqcPrivate21_cleanScratch φ → cvqcPrivate21_cleanScratch (runLayer ([.x squareWire] ++ smallWord b) φ) :=
    cvqcPrivate21_clean_append _ _ cvqcPrivate21_squareX_clean (cvqcPrivate21_smallWord_clean b)
  have hAZ : ∀ φ, cvqcPrivate21_cleanScratch φ → cvqcPrivate21_cleanScratch (runLayer (smallWord a ++ [.s squareWire, .s squareWire]) φ) :=
    cvqcPrivate21_clean_append _ _ (cvqcPrivate21_smallWord_clean a) hZ
  fin_cases i <;> fin_cases j
  · exact cvqcPrivate21_squareX_clean ψ h
  · exact cvqcPrivate21_smallWord_clean a ψ h
  · exact hXA ψ h
  · exact cvqcPrivate21_smallWord_clean b ψ h
  · exact hZ ψ h
  · exact cvqcPrivate21_clean_append _ _ (cvqcPrivate21_smallWord_clean b) hZ ψ h
  · exact hXB ψ h
  · exact hAZ ψ h
  · exact cvqcPrivate21_clean_append _ _ hXB hAZ ψ h

theorem observableWord_clean (q : Observable 9) (ψ : QState observableWidth)
    (h : ∀ x, x conjugationScratch = true → ψ x = 0) :
    ∀ x, x conjugationScratch = true → runLayer (observableWord q) ψ x = 0 := by
  cases q
  · exact cvqcPrivate21_smallWord_clean _ ψ h
  · exact cvqcPrivate21_squareWord_clean _ _ _ _ ψ h

private theorem cvqcPrivate21_scratch_clear (x : Qubits observableWidth) :
    (∀ j : Fin observableWidth, 11 ≤ j.val → x j = false) ↔ x conjugationScratch = false := by
  constructor
  · intro h
    exact h conjugationScratch (by decide)
  · intro h j hj
    have hJ : j = conjugationScratch := Fin.ext (by
      have hl := j.isLt
      change j.val < 12 at hl
      change j.val = 11
      omega)
    rw [hJ, h]

private theorem cvqcPrivate21_seeded_scratch (ψ : QState 11) : cvqcPrivate21_cleanScratch (auxiliarySeed cvqcPrivate21_hFit ψ) := by
  intro x hx
  apply if_neg
  intro h
  exact Bool.noConfusion (((cvqcPrivate21_scratch_clear x).mp h).symm.trans hx)

/-- The physical observable is compressed to the eleven Bell halves after
its one internal scratch bit has returned to zero. -/
def observableMatrix (q : Observable 9) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  (nativeSeedMatrix cvqcPrivate21_hFit [observableWord q]).submatrix (auxiliaryBasis cvqcPrivate21_hFit) id

/-- This is the exact live action of every native small and Magic Square word
with its internal scratch initialized to zero. -/
theorem observableMatrix_run (q : Observable 9) (ψ : QState 11) :
    runLayer (observableWord q) (auxiliarySeed cvqcPrivate21_hFit ψ) =
      auxiliarySeed cvqcPrivate21_hFit (observableMatrix q *ᵥ ψ) := by
  funext x
  cases hs : x conjugationScratch
  · have hClean := (cvqcPrivate21_scratch_clear x).mpr hs
    have he := auxiliaryBasis_of_clean cvqcPrivate21_hFit x hClean
    have hR : auxiliarySeed cvqcPrivate21_hFit (observableMatrix q *ᵥ ψ) x =
        (observableMatrix q *ᵥ ψ) (x ∘ Fin.castLEEmb cvqcPrivate21_hFit) := if_pos hClean
    change runLayered [observableWord q] (auxiliarySeed cvqcPrivate21_hFit ψ) x = _
    rw [hR, ← nativeSeedMatrix_mulVec cvqcPrivate21_hFit [observableWord q]]
    simp only [Matrix.mulVec, dotProduct, observableMatrix, Matrix.submatrix_apply, id_eq, he]
  · have hR : auxiliarySeed cvqcPrivate21_hFit (observableMatrix q *ᵥ ψ) x = 0 := by
      apply if_neg
      intro h
      exact Bool.noConfusion (((cvqcPrivate21_scratch_clear x).mp h).symm.trans hs)
    rw [hR]
    exact observableWord_clean q _ (cvqcPrivate21_seeded_scratch ψ) x hs

theorem observableMatrix_unitary (q : Observable 9) :
    (observableMatrix q)ᴴ * observableMatrix q = 1 := by
  let e := auxiliaryBasis cvqcPrivate21_hFit
  let U := nativeSeedMatrix cvqcPrivate21_hFit [observableWord q]
  have hZero (x : Qubits observableWidth) (h : x ∉ Set.range e) (i : Qubits 11) : U x i = 0 := by
    have hx : x conjugationScratch = true := by
      apply Bool.eq_true_of_not_eq_false
      intro he
      exact h ⟨x ∘ Fin.castLEEmb cvqcPrivate21_hFit, auxiliaryBasis_of_clean cvqcPrivate21_hFit x ((cvqcPrivate21_scratch_clear x).mpr he)⟩
    rw [show U x i = _ from nativeSeedMatrix_apply cvqcPrivate21_hFit [observableWord q] x i]
    exact observableWord_clean q _ (cvqcPrivate21_seeded_scratch _) x hx
  ext i j
  change ((U.submatrix e id)ᴴ * U.submatrix e id) i j = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  let image := Finset.univ.map e
  let F (x : Qubits observableWidth) := star (U x i) * U x j
  have hSum : (∑ x ∈ image, F x) = ∑ x, F x := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    have hR : x ∉ Set.range e := by
      rintro ⟨r, rfl⟩
      exact hx (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    simp only [F, hZero x hR i, star_zero, zero_mul]
  change (∑ x : Qubits 11, F (e x)) = _
  have hMap : (∑ x ∈ image, F x) = ∑ x, F (e x) := Finset.sum_map ..
  rw [← hMap, hSum]
  change (Uᴴ * U) i j = _
  rw [nativeSeedMatrix_isometry]

theorem observableMatrix_eq_of_run (q : Observable 9) (M : Matrix (Qubits 11) (Qubits 11) ℂ)
    (h : ∀ ψ : QState 11, runLayer (observableWord q) (auxiliarySeed cvqcPrivate21_hFit ψ) =
      auxiliarySeed cvqcPrivate21_hFit (M *ᵥ ψ)) : observableMatrix q = M := by
  ext x i
  let e := auxiliaryBasis cvqcPrivate21_hFit
  let ψ : QState 11 := Pi.single i 1
  have he := congrFun ((observableMatrix_run q ψ).symm.trans (h ψ)) (e x)
  have hClean := auxiliaryBasis_clean cvqcPrivate21_hFit x
  have hIn : e x ∘ Fin.castLEEmb cvqcPrivate21_hFit = x :=
    funext (Steane.replaceBits_inside (Fin.castLEEmb cvqcPrivate21_hFit) (fun _ => false) x)
  have hA : auxiliarySeed cvqcPrivate21_hFit (observableMatrix q *ᵥ ψ) (e x) =
      (observableMatrix q *ᵥ ψ) (e x ∘ Fin.castLEEmb cvqcPrivate21_hFit) := if_pos hClean
  have hB : auxiliarySeed cvqcPrivate21_hFit (M *ᵥ ψ) (e x) =
      (M *ᵥ ψ) (e x ∘ Fin.castLEEmb cvqcPrivate21_hFit) := if_pos hClean
  rw [hA, hB, hIn] at he
  change (observableMatrix q *ᵥ Pi.single i 1) x = (M *ᵥ Pi.single i 1) x at he
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPerfectBasisScore


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private def cvqcPrivate22_bankBit (a : Qubits 11) (i : Fin 9) : Bool :=
  a (Fin.castLEEmb (by decide : 9 ≤ 11) i)

private theorem cvqcPrivate22_bodyReport_length (a : Qubits secondBodyWidth) : (bodyReport a).length = 9 :=
  List.length_ofFn

private theorem cvqcPrivate22_basisOutcome_bit (a : Qubits 11) (i : Fin 9) :
    (bodyReport (basisOutcome a)).getD i.val false = cvqcPrivate22_bankBit a i := by
  rw [basisOutcome_report, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

private theorem cvqcPrivate22_basisTrial_acceptsReport (u v : Basis 9) (check : Str → Str → Bool) (a b : Qubits 11) :
    (⟨.basis u, .basis v, check⟩ : Trial 9).acceptsReport (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) =
      check (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) := by
  let x := bodyReport (basisOutcome a)
  let y := bodyReport (basisOutcome b)
  have hx : x.length = 9 := cvqcPrivate22_bodyReport_length _
  have hy : y.length = 9 := cvqcPrivate22_bodyReport_length _
  change (decide ((x.take 9).length = 9 ∧ (y.take 9).length = 9) && check (x.take 9) (y.take 9)) = check x y
  rw [(List.take_eq_self_iff x).mpr hx.le, (List.take_eq_self_iff y).mpr hy.le]
  simp only [hx, hy]
  rfl

private theorem cvqcPrivate22_matrixEPRWeight_same_of_different (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1)
    (a b : Bool) (h : a ≠ b) : matrixEPRWeight U U a b = 0 := by
  have hu' := mul_eq_one_comm.mp hU
  rw [matrixEPRWeight, hu', Matrix.one_apply_ne h.symm, norm_zero, zero_pow (by decide), mul_zero]

/-- Any two-basis trial whose rule follows from all shared axes agreeing has
perfect completeness for the actual native strategy. -/
theorem idealBasisTrial_perfect (u v : Basis 9) (check : Str → Str → Bool)
    (h : (⟨.basis u, .basis v, check⟩ : Trial 9).WithinFrame)
    (hCheck : ∀ a b : Qubits 11,
      (∀ i : Fin 9, axes u i = axes v i → cvqcPrivate22_bankBit a i = cvqcPrivate22_bankBit b i) →
      check (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) = true) :
    idealSourceTrialScore (⟨.basis u, .basis v, check⟩ : Trial 9) h = 1 := by
  let t : Trial 9 := ⟨.basis u, .basis v, check⟩
  let U := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout u)
  let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout v)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  let W j := matrixEPRWeight (basisLocal u j) (basisLocal v j)
  change (∑ a : Qubits secondBodyWidth, ∑ b : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport a) (bodyReport b) then ‖eprOutput c U V b a‖ ^ 2 else 0) = _
  rw [basisPair_born u v t.acceptsReport]
  have hm (a b : Qubits 11) :
      (if t.acceptsReport (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) then
        ∏ j : Fin 11, W j (a j) (b j) else 0) = ∏ j : Fin 11, W j (a j) (b j) := by
    rw [cvqcPrivate22_basisTrial_acceptsReport u v check]
    by_cases hTag : ∀ i : Fin 9, axes u i = axes v i → cvqcPrivate22_bankBit a i = cvqcPrivate22_bankBit b i
    · rw [if_pos (hCheck a b hTag)]
    · push Not at hTag
      obtain ⟨i, hi, hneq⟩ := hTag
      let j : Fin 11 := Fin.castLEEmb (by decide : 9 ≤ 11) i
      have hU : basisLocal u j = bobLocalMeasurement (axes u i) := basisLocal_bank u i
      have hV : basisLocal v j = bobLocalMeasurement (axes v i) := basisLocal_bank v i
      have hZero : (∏ j : Fin 11, W j (a j) (b j)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        unfold W
        rw [hU, hV, hi]
        exact cvqcPrivate22_matrixEPRWeight_same_of_different _ (bobLocalMeasurement_unitary _) _ _ hneq
      rw [hZero]
      simp
  have hAll (j : Fin 11) : (∑ r : Bool × Bool, W j r.1 r.2) = 1 :=
    matrixEPRWeight_normalized _ _ (basisLocal_unitary u j) (basisLocal_unitary v j)
  have hNorm := product_filter_one W 0 (fun _ _ => true) (fun j _ => hAll j)
  simp only [if_true] at hNorm
  conv_lhs =>
    enter [2, a, 2, b]
    rw [hm]
  exact hNorm.trans (hAll 0)

/-- Agreement on the overlap of the pure and mixed source axes is perfect. -/
theorem idealMixedBasis_perfect (w : Axis) (ww : Fin 9 → Axis) (h : (mixedBasis w ww).WithinFrame) :
    idealSourceTrialScore (mixedBasis w ww) h = 1 := by
  apply idealBasisTrial_perfect
  intro a b hab
  apply decide_eq_true
  intro i hi
  have h := hab i hi.symm
  change (bodyReport (basisOutcome a)).getD i.val false =
    (bodyReport (basisOutcome b)).getD i.val false
  rw [cvqcPrivate22_basisOutcome_bit, cvqcPrivate22_basisOutcome_bit]
  exact h

theorem idealEqualBasis_perfect (u : Basis 9)
    (h : (⟨.basis u, .basis u, fun a b => a == b⟩ : Trial 9).WithinFrame) :
    idealSourceTrialScore (⟨.basis u, .basis u, fun a b => a == b⟩ : Trial 9) h = 1 := by
  apply idealBasisTrial_perfect
  intro a b hab
  apply beq_iff_eq.mpr
  rw [basisOutcome_report, basisOutcome_report]
  exact congrArg List.ofFn (funext fun i => hab i rfl)

theorem idealMixedBasis_wrapper_perfect (w : Axis) (ww : Fin 9 → Axis) (c m : Bool)
    (h : (wrapConsistency (mixedBasis w ww) c m).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (mixedBasis w ww) c m) h = 1 := by
  cases c
  · exact idealMixedBasis_perfect w ww h
  · cases m
    · exact idealEqualBasis_perfect (.pure w) h
    · exact idealEqualBasis_perfect (.mixed ww) h

theorem sourceTrial_mixed3_ideal (c : SourceTestCoins) (h : c.item = 3) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 := by
  let w := if c.selectBit then F else G
  have hTrial : sourceTrial c = wrapConsistency (mixedBasis w (alternatingGF 9))
      c.consistent c.secondMarginal := by
    simp [sourceTrial, cliffordTrial, h]
    rfl
  exact Eq.ndrec (motive := fun q => ∀ h : q.WithinFrame, idealSourceTrialScore q h = 1)
    (idealMixedBasis_wrapper_perfect w (alternatingGF 9) c.consistent c.secondMarginal)
    hTrial.symm (cliffordTrial_withinFrame c)

theorem sourceTrial_mixed5_ideal (c : SourceTestCoins) (h : c.item = 5) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 := by
  have hTrial : sourceTrial c = wrapConsistency (mixedBasis c.pureAxis c.mixed)
      c.consistent c.secondMarginal := by
    simp [sourceTrial, cliffordTrial, h]
    rfl
  exact Eq.ndrec (motive := fun q => ∀ h : q.WithinFrame, idealSourceTrialScore q h = 1)
    (idealMixedBasis_wrapper_perfect c.pureAxis c.mixed c.consistent c.secondMarginal)
    hTrial.symm (cliffordTrial_withinFrame c)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPhaseSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def phaseGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 6

theorem dotBits_coordinateMask {k : ℕ} (j : Fin k) :
    dotBits (coordinateMask j) (coordinateMask j) = true := by
  unfold dotBits
  rw [Finset.sum_eq_single j]
  · simp [coordinateMask]
  · intro i _ hi
    change (coordinateMask j i && coordinateMask j i) = false
    simp [coordinateMask, hi]
  · simp

/-- The checked source relations force the honest-sign square for the
prover's physical phase operator, including the one necessary right insertion. -/
theorem pauliPhase_square_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (j : Fin 9) :
    let D := pauliPhaseOperator B j
    sourceQuestionError S κ L first prep q (D * D + 1) ≤ 679040 * sourceLocalLoss bits ε η + 94768 * η := by
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  let E := sourceQuestionError S κ L first prep q
  let a := coordinateMask j
  let x := pauliBasisMatrix B X a
  let y := pauliBasisMatrix B Y a
  let z := pauliBasisMatrix B Z a
  let D := pauliPhaseOperator B j
  let Q : Question 9 := .basis (.pure Z)
  have hBudget : largeParityGateBudget B ≤ phaseGateBudget B := by
    unfold largeParityGateBudget magicSquareGateBudget phaseGateBudget
    omega
  have hAnti (u v : Fin 3) (hne : v ≠ u) :
      let U := pauliBasisMatrix B (sourceAxes false u) a
      let V := pauliBasisMatrix B (sourceAxes false v) a
      E (U * V + V * U) ≤ 42432 * δ + 5920 * η := by
    have h := largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore (hHide.mono hBudget)
      wire hOut q hFit false u v hne a a
    have hp : dotBits a a = true := dotBits_coordinateMask j
    simpa only [hp, answerSign, if_true, neg_one_smul, sub_neg_eq_add] using h
  have hzX : E (z * x + x * z) ≤ 42432 * δ + 5920 * η := hAnti 2 0 (by decide)
  have hyX : E (y * x + x * y) ≤ 42432 * δ + 5920 * η := hAnti 1 0 (by decide)
  have hyZ : E (y * z + z * y) ≤ 42432 * δ + 5920 * η := hAnti 1 2 (by decide)
  let u := pauliBasisWord B X a ++ pauliBasisWord B Y a
  let v := pauliBasisWord B Y a ++ pauliBasisWord B X a ++ nativeNegation wire
  let w := pauliBasisWord B Z a
  have hApp (p r : Layered n) (f : QState n) : runLayered (p ++ r) f = runLayered r (runLayered p f) :=
    List.foldl_append
  have hDiff (f : QState n) : runLayered u f - runLayered v f = (y * x + x * y) *ᵥ f := by
    simp only [u, v, hApp, pauliBasisWord_run, nativeNegation_run, x, y, Matrix.mulVec_mulVec,
      sub_neg_eq_add, Matrix.add_mulVec]
  have hAppN (p r : Layered n) : numInstr (p ++ r) = numInstr p + numInstr r := by simp [numInstr]
  have hSizeX := pauliBasisWord_numInstr_le B X a
  have hSizeY := pauliBasisWord_numInstr_le B Y a
  have hSizeZ : numInstr w ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length :=
    pauliBasisWord_numInstr_le B Z a
  have hSize : numInstr u + numInstr v + 2 * numInstr w ≤ phaseGateBudget B := by
    have hn : numInstr (nativeNegation wire) = 6 := rfl
    simp only [u, v, hAppN, hn, phaseGateBudget]
    omega
  let T := wrapConsistency (smallLarge (.pure Z) a) true true
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨c, hc, he⟩ := sourceTrial_smallLarge (sampleSourceCoins 0 (fun i => i.elim0)) false 2 a true true
    exact ⟨c, by rw [hc]; decide, he⟩
  let expected (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun i => (decodedLabel S κ L ℓ r (Q.fixedCode ℓ) decode).getD i.val false) a
  have hm := (pureParity_marginal_loss S κ L first B prep decode Z a hOut).trans hLoss
  have hs := sourceQuestionError_native_switching S κ L first B prep u v (y * x + x * y) hDiff
    q Q hFit (by change 0 ≤ 3; decide) Q.code (reportMask a) (phaseGateBudget B) δ η expected hm hSize hHide
  change E ((y * x + x * y) * z) ≤ 2 * E (y * x + x * y) + 32 * δ + 12 * η at hs
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ =>
    pauliPhaseOperator_square_defect B j (φ r)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Matrix.mulVec_mulVec] at hSum
  change E (D * D + 1) ≤ 4 * (E (z * x + x * z) + E ((y * x + x * y) * z) + E (y * z + z * y)) at hSum
  change E (D * D + 1) ≤ 679040 * δ + 94768 * η
  linarith

end QSampVerif.HNTest

end


