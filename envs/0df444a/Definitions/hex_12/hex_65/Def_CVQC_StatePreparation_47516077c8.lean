-- Prove2me | Definitions.hex_12.hex_65.Def_CVQC_StatePreparation_47516077c8
-- name    : CVQC_StatePreparation_47516077c8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T22:31:15.833321+00:00
-- url     : https://prove2.me/theorems/1265787d-4f34-5115-8cd6-9e7fe9fcac75
-- title:
--   Joint conjugation and controlled-observable soundness
-- statement:
--   - **HN Conjugation Joint Soundness.** The two native marginals of each joint control-Z question certify the commutator of its separately measured observables on every source question.
--   - **HN Conjugation Projected Switching.** The same native eight-term combination switches the controlled error or either of its signed blocks on the exact compiled first-round family.
--   - **HN Controlled Soundness.** Protocol 4's two conditioned comparisons characterize the native controlled observable, uniformly over the hidden first question.
--   - **HN Even Product Soundness.** The three literal comparisons of Protocol 8 bound the signed product of the two complete-report observables on any framed source question.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNConjugationJointSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationJointSoundness.lean), [Lem_QSampVerif_HNConjugationProjectedSwitching](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationProjectedSwitching.lean), [Lem_QSampVerif_HNControlledSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNControlledSoundness.lean), [Lem_QSampVerif_HNEvenProductSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNEvenProductSoundness.lean), [Lem_QSampVerif_HNHonestParityConsistency](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestParityConsistency.lean), [Lem_QSampVerif_HNMixedParitySoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMixedParitySoundness.lean), [Lem_QSampVerif_HNNativeObservablePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeObservablePlacement.lean), [Lem_QSampVerif_HNParitySuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNParitySuffix.lean), [Lem_QSampVerif_HNPauliGenerators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPauliGenerators.lean), [Lem_QSampVerif_HNPhaseTransfer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPhaseTransfer.lean), [Lem_QSampVerif_HNConjugationSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationSoundness.lean), [Lem_QSampVerif_HNMixedParityProducts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMixedParityProducts.lean), [Lem_QSampVerif_HNNativeParityAlgebra](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeParityAlgebra.lean), [Lem_QSampVerif_HNNativeSmallOperators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeSmallOperators.lean), [Lem_QSampVerif_HNOddYSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNOddYSoundness.lean), [Lem_QSampVerif_HNOrderedParityReadouts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNOrderedParityReadouts.lean), [Lem_QSampVerif_HNPauliGMultiplication](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPauliGMultiplication.lean), [Lem_QSampVerif_HNPhaseCommutation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPhaseCommutation.lean), [Lem_QSampVerif_HNPhasePowerMultiply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPhasePowerMultiply.lean), [Lem_QSampVerif_HNConjugationMixedProducts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationMixedProducts.lean), [Lem_QSampVerif_HNConjugationPureProducts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationPureProducts.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationJointSoundness.lean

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

import Definitions.hex_89.hex_41.Def_CVQC_StatePreparation_6484c888ce
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationJointSoundness


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The two native marginals of each joint control-Z question certify the
commutator of its separately measured observables on every source question. -/
theorem conjugationJointCommutator_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (flag : Bool) :
    let p := sourceConjugationLabels relation a b
    let o : ConjugationObservable := if flag then .b else .a
    let A := smallAnswerMatrix B (o.question p)
    let Z := smallAnswerMatrix B (ConjugationObservable.controlZ.question p)
    sourceQuestionError S κ L first prep q (A * Z - Z * A) ≤ 640 * sourceLocalLoss bits ε η + 192 * η := by
  let p := sourceConjugationLabels relation a b
  let o : ConjugationObservable := if flag then .b else .a
  let obs (j : Bool) : ConjugationObservable := if j then .controlZ else o
  let U (j : Bool) := smallAnswerMatrix B ((obs j).question p)
  let msg := (conjugateCharacterization p.1 p.2.1 2 flag).second.code
  let read (j : Bool) (s : Str) := s.getD j.toNat false
  let V (j : Bool) := B.responseSign msg (read j)
  let δ := sourceLocalLoss bits ε η
  let E := sourceQuestionError S κ L first prep q
  have hOut' : 0 < B.outW.length := by omega
  let mask (j : Bool) : List (Fin B.outW.length) := [⟨j.toNat, by cases j <;> simp_all <;> omega⟩]
  have hRead (j : Bool) : parityReport ((mask j).map Fin.val) = read j := parityReport_single _
  let u (j : Bool) := smallAnswerWord B ((obs j).question p) hOut'
  let v (j : Bool) := B.nativeParityReflection msg (mask j)
  have hBare (j : Bool) : E (U j - V j) ≤ 16 * δ + 4 * η := by
    have h := conjugateMarginal_error_of_hiding S κ L first B prep decode δ η p.1 p.2.1 flag j hOut q hFit
      (fun mode => conjugateTrialLoss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b
        (conjugateMarginalSlot flag j) flag mode) hHide
    cases flag <;> cases j <;> exact h
  have hInserted (j : Bool) : E ((U j - V j) * U (!j)) ≤ 64 * δ + 20 * η := by
    have hRun (z : QState n) : runLayered (u j) z - runLayered (v j) z = (U j - V j) *ᵥ z := by
      have hU : runLayered (u j) z = U j *ᵥ z := smallAnswerWord_run _ _ _ _
      have hV : runLayered (v j) z = V j *ᵥ z := by
        change runLayered (B.nativeParityReflection msg (mask j)) z = _
        rw [B.nativeParityReflection_run, hRead]
      rw [hU, hV, Matrix.sub_mulVec]
    have hCap : numInstr (u j) + numInstr (v j) + 2 * numInstr (u (!j)) ≤ largeParityGateBudget B := by
      have hu (i : Bool) : numInstr (u i) ≤ 8 * (n + numInstr B.circ) + 2 := smallAnswerWord_numInstr_le _ _ _
      have ha := hu j
      have hz := hu (!j)
      have hv := B.nativeParityReflection_numInstr_le msg (mask j)
      rw [show (mask j).length = 1 from rfl] at hv
      change numInstr (v j) ≤ _ at hv
      unfold largeParityGateBudget magicSquareGateBudget
      omega
    have hs := conjugationDifference_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hOut' q hFit
      relation a b (obs (!j)) (largeParityGateBudget B) (u j) (v j) (U j - V j) hRun hCap hHide
    change E ((U j - V j) * U (!j)) ≤ 2 * E (U j - V j) + 32 * δ + 12 * η at hs
    linarith only [hs, hBare j]
  have hVIso (j : Bool) : (V j)ᴴ * V j = 1 := by
    unfold V
    rw [B.responseSign_hermitian, B.responseSign_square]
  have hComm : V false * V true = V true * V false := by
    simp only [V, B.responseSign_mul_xor]
    congr 1
    funext raw
    exact Bool.xor_comm _ _
  let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
    (runLayered prep (zeroState n))
  have hb := conjugation_joint_marginals_commute (U false) (U true) (V false) (V true)
    (hVIso false) (hVIso true) hComm φ
  change E (U false * U true - U true * U false) ≤ 4 * (E ((U false - V false) * U true) +
    E (U true - V true) + E ((V true - U true) * U false) + E (V false - U false)) at hb
  have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
  rw [← neg_sub (U true) (V true), Matrix.neg_mul, hNeg, ← neg_sub (U false) (V false), hNeg] at hb
  have hXZ : E ((U false - V false) * U true) ≤ 64 * δ + 20 * η := hInserted false
  have hZX : E ((U true - V true) * U false) ≤ 64 * δ + 20 * η := hInserted true
  change E (U false * U true - U true * U false) ≤ _
  linarith only [hb, hXZ, hZX, hBare false, hBare true]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationProjectedSwitching


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private def cvqcPrivate2_projectedConjugationTerms : Option Bool → Fin 8 → (Bool × List ConjugationObservable)
  | none => ![(false, [.r, .b]), (true, [.a, .r]),
      (false, [.controlZ, .r, .b]), (true, [.controlZ, .a, .r]),
      (false, [.r, .a]), (true, [.b, .r]),
      (true, [.controlZ, .r, .a]), (false, [.controlZ, .b, .r])]
  | some false => ![(false, [.a, .r]), (true, [.r, .b]),
      (false, [.controlZ, .a, .r]), (true, [.controlZ, .r, .b]),
      (false, []), (true, []), (false, []), (true, [])]
  | some true => ![(false, [.r, .a]), (true, [.b, .r]),
      (true, [.controlZ, .r, .a]), (false, [.controlZ, .b, .r]),
      (false, []), (true, []), (false, []), (true, [])]

noncomputable def projectedConjugationMatrix {n : ℕ} (B : RoundStep n) (p : ConjugationLabels)
    (block : Option Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  let A := smallAnswerMatrix B (ConjugationObservable.a.question p)
  let D := smallAnswerMatrix B (ConjugationObservable.b.question p)
  let R := smallAnswerMatrix B (ConjugationObservable.r.question p)
  let Z := smallAnswerMatrix B (ConjugationObservable.controlZ.question p)
  match block with
  | none => controlProjection Z false * (R * D - A * R) + controlProjection Z true * (R * A - D * R)
  | some false => controlProjection Z false * (A * R - R * D)
  | some true => controlProjection Z true * (R * A - D * R)

private theorem cvqcPrivate2_projectedConjugationTerms_length (block : Option Bool) (j : Fin 8) :
    (cvqcPrivate2_projectedConjugationTerms block j).2.length ≤ 3 := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  cases block with
  | none => rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | some f => cases f <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem cvqcPrivate2_projectedConjugationTerms_sum {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) (block : Option Bool) :
    (∑ j : Fin 8, answerSign (cvqcPrivate2_projectedConjugationTerms block j).1 •
      conjugationWordMatrix B p (cvqcPrivate2_projectedConjugationTerms block j).2) =
      (2 : ℂ) • projectedConjugationMatrix B p block := by
  cases block with
  | none =>
    simp only [cvqcPrivate2_projectedConjugationTerms, projectedConjugationMatrix, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, conjugationWordMatrix, mul_one, add_zero,
      controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
      Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.neg_mul, ← Matrix.mul_assoc]
    module
  | some flag =>
    cases flag <;>
      simp only [cvqcPrivate2_projectedConjugationTerms, projectedConjugationMatrix, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, conjugationWordMatrix, mul_one, add_zero,
        controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
        Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.neg_mul, ← Matrix.mul_assoc] <;>
      module

private def cvqcPrivate2_nativeProjectedConjugationWord {n : ℕ} (B : RoundStep n) (p : ConjugationLabels)
    (h : 0 < B.outW.length) (wire : Fin n) (block : Option Bool) (j : Qubits 3) : Layered n :=
  let t := cvqcPrivate2_projectedConjugationTerms block (bitsEquivFin 3 j)
  nativeConjugationWord B p h t.2 ++ (if t.1 then nativeNegation wire else [])

private theorem cvqcPrivate2_nativeProjectedConjugationWord_size_le {n : ℕ} (B : RoundStep n) (p : ConjugationLabels)
    (h : 0 < B.outW.length) (wire : Fin n) (block : Option Bool) (j : Qubits 3) :
    numInstr (cvqcPrivate2_nativeProjectedConjugationWord B p h wire block j) ≤ 3 * (8 * (n + numInstr B.circ) + 2) + 6 := by
  let t := cvqcPrivate2_projectedConjugationTerms block (bitsEquivFin 3 j)
  have hSize := nativeConjugationWord_size_le B p h t.2
  have hLength : t.2.length ≤ 3 := cvqcPrivate2_projectedConjugationTerms_length block (bitsEquivFin 3 j)
  have hSuffix : numInstr (if t.1 then nativeNegation wire else []) ≤ 6 := by
    split
    · change 6 ≤ 6
      decide
    · change 0 ≤ 6
      decide
  have hAppend (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  change numInstr (nativeConjugationWord B p h t.2 ++ (if t.1 then nativeNegation wire else [])) ≤ _
  rw [hAppend]
  exact Nat.add_le_add (hSize.trans (Nat.mul_le_mul_right _ hLength)) hSuffix

private theorem cvqcPrivate2_nativeProjectedConjugationWord_sum_run {n : ℕ} (B : RoundStep n) (p : ConjugationLabels)
    (h : 0 < B.outW.length) (wire : Fin n) (block : Option Bool) (z : QState n) :
    (∑ j, runLayered (cvqcPrivate2_nativeProjectedConjugationWord B p h wire block j) z) =
      ((2 : ℂ) • projectedConjugationMatrix B p block) *ᵥ z := by
  have hAppend (a b : Layered n) (v : QState n) : runLayered (a ++ b) v = runLayered b (runLayered a v) :=
    List.foldl_append
  have hSuffix (f : Bool) (v : QState n) : runLayered (if f then nativeNegation wire else []) v = answerSign f • v := by
    cases f <;> simp [answerSign, nativeNegation_run] <;> rfl
  simp only [cvqcPrivate2_nativeProjectedConjugationWord, hAppend, hSuffix, nativeConjugationWord_run, ← Matrix.smul_mulVec]
  calc
    _ = ∑ i : Fin 8, (answerSign (cvqcPrivate2_projectedConjugationTerms block i).1 •
        conjugationWordMatrix B p (cvqcPrivate2_projectedConjugationTerms block i).2) *ᵥ z :=
      (bitsEquivFin 3).sum_comp (fun i => (answerSign (cvqcPrivate2_projectedConjugationTerms block i).1 •
        conjugationWordMatrix B p (cvqcPrivate2_projectedConjugationTerms block i).2) *ᵥ z)
    _ = _ := by rw [← Matrix.sum_mulVec, cvqcPrivate2_projectedConjugationTerms_sum]

/-- The same native eight-term combination switches the controlled error
or either of its signed blocks on the exact compiled first-round family. -/
theorem projectedConjugation_switch_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (block : Option Bool) (o : ConjugationObservable) :
    let p := sourceConjugationLabels relation a b
    let D := projectedConjugationMatrix B p block
    let U := smallAnswerMatrix B (o.question p)
    let E := sourceQuestionError S κ L first prep q
    let loss := 128 * sourceLocalLoss bits ε η + 48 * η
    E (D * U) ≤ 2 * E D + loss ∧ E D ≤ 2 * E (D * U) + loss := by
  let p := sourceConjugationLabels relation a b
  let U := smallAnswerMatrix B (o.question p)
  let D := projectedConjugationMatrix B p block
  let w := cvqcPrivate2_nativeProjectedConjugationWord B p hOut wire block
  let E := sourceQuestionError S κ L first prep q
  have hCap (j : Qubits 3) : numInstr (smallAnswerWord B (o.question p) hOut) + numInstr (w j) ≤ conjugationGateBudget B := by
    have hu := smallAnswerWord_numInstr_le B (o.question p) hOut
    have hw : numInstr (w j) ≤ 3 * (8 * (n + numInstr B.circ) + 2) + 6 := cvqcPrivate2_nativeProjectedConjugationWord_size_le _ _ _ _ _ _
    unfold conjugationGateBudget
    omega
  have hs := conjugationCombination_switch_of_score S κ L bits first B prep decode ε η hChsh hScore hOut q hFit relation a b
    o (conjugationGateBudget B) w ((2 : ℂ) • D) (cvqcPrivate2_nativeProjectedConjugationWord_sum_run B p hOut wire block) hCap hHide
  change E (((2 : ℂ) • D) * U) ≤ 2 * E ((2 : ℂ) • D) + _ ∧
    E ((2 : ℂ) • D) ≤ 2 * E (((2 : ℂ) • D) * U) + _ at hs
  dsimp only [E] at hs
  rw [Matrix.smul_mul, sourceQuestionError_two_smul, sourceQuestionError_two_smul] at hs
  norm_num at hs
  exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNControlledSoundness


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem controlProjections_sum {I : Type*} [DecidableEq I] (Z : Matrix I I ℂ) :
    controlProjection Z false + controlProjection Z true = 1 := by
  simp only [controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul]
  module

theorem controlProjections_sub {I : Type*} [DecidableEq I] (Z : Matrix I I ℂ) :
    controlProjection Z false - controlProjection Z true = Z := by
  simp only [controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul]
  module

private theorem cvqcPrivate3_native_wrong_joint_effect {n : ℕ} (B : RoundStep n) (q : Str) (flag : Bool) (lab : Str) :
    nativeJointBitEffect B q (!reportBit lab) flag =
      1 - B.responseEffect q (conjugateConditionAgrees flag lab) := by
  rw [← B.responseEffect_compl]
  unfold nativeJointBitEffect
  congr 1
  funext raw
  unfold conjugateConditionAgrees
  change ((reportBit raw == !reportBit lab) && (raw.getD 1 false == flag)) = _
  cases flag <;> cases reportBit lab <;> cases reportBit raw <;> cases raw.getD 1 false <;> decide

/-- Protocol 4's two conditioned comparisons characterize the native
controlled observable, uniformly over the hidden first question. -/
theorem controlledComparison_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (p r : ParityLabel 9)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (hLoss : ∀ j flag wrap, conjugateTrialLoss S κ L first B prep decode p r j flag wrap ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (controlledCombinationGateCap B) η) :
    sourceQuestionError S κ L first prep q (controlledComparisonMatrix B p r) ≤ 1936 * ε + 528 * η := by
  let ℓ := Question.frameWidth 9
  let Q (j : Fin 4) := (conjugateCharacterization p r j false).first
  let qC := Q 2
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let init (f : Question 9) (rec : R) := compiledCHSHFirstState S κ L ℓ first (f.fixedCode ℓ)
    (runLayered prep (zeroState n)) rec
  let bit (f : Question 9) (rec : R) := reportBit (decodedLabel S κ L ℓ rec (f.fixedCode ℓ) decode)
  let U (flag : Bool) := smallAnswerMatrix B (Q (if flag then 1 else 0))
  let Z := smallAnswerMatrix B (Q 3)
  let C := smallAnswerMatrix B qC
  let P (flag : Bool) := controlProjection Z flag
  let joint (flag : Bool) := (conjugateCharacterization p r 2 flag).second.code
  let V (flag control : Bool) := B.responseSign (joint flag) (fun z => z.getD control.toNat false)
  let E := sourceQuestionError S κ L first prep qC
  have hPos : 0 < B.outW.length := by omega
  have hSmall (j : Fin 4) : (Q j).jointSize ≤ 3 := by change 0 ≤ 3; decide
  have hC : qC.jointSize ≤ 3 := hSmall 2
  have hChoice (flag : Bool) : (if flag then P true else P false) = P flag := by cases flag <;> rfl
  have hP : P false + P true = 1 := controlProjections_sum Z
  have hZ : P false - P true = Z := controlProjections_sub Z
  have hMarginal (flag control : Bool) : E ((if control then Z else U flag) - V flag control) ≤ 16 * ε + 4 * η := by
    have h := conjugateMarginal_error_of_hiding S κ L first B prep decode ε η p r flag control hOut qC hC
      (fun wrap => hLoss (conjugateMarginalSlot flag control) flag wrap) hHide
    cases flag <;> cases control <;> exact h
  have hRight (flag : Bool) : E ((U flag - V flag false) * Z) ≤ 64 * ε + 20 * η := by
    let m₀ : List (Fin B.outW.length) := [⟨0, hPos⟩]
    let u := smallAnswerWord B (Q (if flag then 1 else 0)) hPos
    let v := B.nativeParityReflection (joint flag) m₀
    let w := B.nativeParityReflection (Q 3).code m₀
    have hD (z : QState n) : runLayered u z - runLayered v z = (U flag - V flag false) *ᵥ z := by
      have hU : runLayered u z = U flag *ᵥ z := smallAnswerWord_run B (Q (if flag then 1 else 0)) hPos z
      have hV : runLayered v z = V flag false *ᵥ z := by
        change runLayered (B.nativeParityReflection (joint flag) m₀) z = _
        rw [B.nativeParityReflection_run]
        change B.responseSign (joint flag) (parityReport (([⟨0, hPos⟩] : List (Fin B.outW.length)).map Fin.val)) *ᵥ z = _
        rw [parityReport_head]
        rfl
      rw [hU, hV, Matrix.sub_mulVec]
    have hSize : numInstr u + numInstr v + 2 * numInstr w ≤ largeParityGateBudget B := by
      have hu := smallAnswerWord_numInstr_le B (Q (if flag then 1 else 0)) hPos
      have hv := B.nativeParityReflection_numInstr_le (joint flag) m₀
      have hw := B.nativeParityReflection_numInstr_le (Q 3).code m₀
      have hLen : m₀.length = 1 := rfl
      rw [hLen] at hv hw
      change numInstr u ≤ _ at hu
      change numInstr v ≤ _ at hv
      change numInstr w ≤ _ at hw
      unfold largeParityGateBudget magicSquareGateBudget
      omega
    have hMatch := (firstMarginal_reportBit_loss S κ L first B prep decode
      (conjugateCharacterization p r 3 false) rfl (hSmall 3)).trans (hLoss 3 false true)
    have hs := sourceQuestionError_native_switching S κ L first B prep u v (U flag - V flag false) hD qC (Q 3) hC
      (hSmall 3) (Q 3).code m₀ (largeParityGateBudget B) ε η (bit (Q 3))
      (by rw [parityReport_head]; exact hMatch) hSize hHide
    rw [parityReport_head] at hs
    change E ((U flag - V flag false) * Z) ≤ 2 * E (U flag - V flag false) + 32 * ε + 12 * η at hs
    have hm : E (U flag - V flag false) ≤ 16 * ε + 4 * η := hMarginal flag false
    linarith only [hs, hm]
  have hSigned (flag : Bool) :
      (∑ rec : R, bornWeight ((U flag * P flag) *ᵥ init qC rec - answerSign (bit qC rec) • (P flag *ᵥ init qC rec))) ≤
        240 * ε + 64 * η := by
    have hProjected := conjugation_right_projection_switch (U flag - V flag false) (P false) (P true) hP flag (init qC)
    rw [hChoice, hZ] at hProjected
    change E ((U flag - V flag false) * P flag) ≤ (E (U flag - V flag false) + E ((U flag - V flag false) * Z)) / 2 at hProjected
    have hm : E (U flag - V flag false) ≤ 16 * ε + 4 * η := hMarginal flag false
    have hProj : E ((U flag - V flag false) * P flag) ≤ 40 * ε + 12 * η := by
      linarith only [hProjected, hm, hRight flag]
    have hControl := native_conditioned_right_marginal_mass B (joint flag) (P false) (P true) hP flag (init qC)
    rw [hChoice, hZ] at hControl
    have hWrong : (∑ rec : R, bornWeight (nativeJointBitEffect B (joint flag) (!(bit qC rec)) flag *ᵥ init qC rec)) ≤ ε := by
      simp only [bit, cvqcPrivate3_native_wrong_joint_effect]
      exact (conjugateCondition_mismatch_le S κ L first B prep decode p r flag).trans (hLoss 2 flag false)
    have hBlock := native_conditioned_signed_block_transfer B (joint flag) (U flag) (P flag) flag (bit qC) (init qC)
    rw [hControl] at hBlock
    change _ ≤ 4 * (E ((U flag - V flag false) * P flag) + E (Z - V flag true) + _) at hBlock
    have hZMarg : E (Z - V flag true) ≤ 16 * ε + 4 * η := hMarginal flag true
    linarith only [hBlock, hProj, hZMarg, hWrong]
  have hWhole : (∑ rec : R, bornWeight (C *ᵥ init qC rec - answerSign (bit qC rec) • init qC rec)) ≤ 4 * ε := by
    have hEq (rec : R) := B.responseSign_bit_branch_defect qC.code (bit qC rec) reportBit (init qC rec)
    simp only [C, smallAnswerMatrix, hEq, ← Finset.mul_sum]
    have hm := (firstMarginal_reportBit_loss S κ L first B prep decode
      (conjugateCharacterization p r 2 false) rfl hC).trans (hLoss 2 false true)
    exact mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)
  have hCompare := conjugation_controlled_characterization C (U false) (U true) (P false) (P true) hP (bit qC) (init qC)
  change E (controlledComparisonMatrix B p r) ≤ _ at hCompare
  have hs := controlledComparison_hiding S κ L first B prep p r wire hPos (fun b => if b then qC else q)
    (by intro b; cases b <;> assumption) η hComb
  change |sourceQuestionError S κ L first prep q (controlledComparisonMatrix B p r) - E (controlledComparisonMatrix B p r)| ≤ _ at hs
  linarith [(abs_le.mp hs).2, hSigned false, hSigned true]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNEvenProductSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def productSign (a : Qubits 9) : Bool := (hammingWeight a / 2) % 2 == 1

theorem sumBool_toNat_modTwo {A : Type*} (s : Finset A) (f : A → Bool) :
    (∑ i ∈ s, f i).toNat = (∑ i ∈ s, (f i).toNat) % 2 := by
  classical
  have hAdd (x y : Bool) : (x + y).toNat = (x.toNat + y.toNat) % 2 := by cases x <;> cases y <;> decide
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hAdd, ih]
    rw [Nat.add_mod (f i).toNat (∑ j ∈ s, (f j).toNat) 2]
    have hx : (f i).toNat % 2 = (f i).toNat := by cases f i <;> decide
    simp only [Nat.add_mod_mod, hx]

theorem dotBits_self_toNat {k : ℕ} (a : Qubits k) :
    (dotBits a a).toNat = hammingWeight a % 2 := by
  have hWeight : (∑ i, (a i).toNat) = hammingWeight a := by
    rw [show (fun i => (a i).toNat) = (fun i => if a i = true then 1 else 0) from by
      funext i
      cases a i <;> rfl]
    exact Finset.sum_boole _ _
  simp only [dotBits, Bool.and_self, sumBool_toNat_modTwo, hWeight]

theorem evenMask_onto {k : ℕ} (a : Qubits (k + 1)) (h : dotBits a a = false) :
    ∃ s : Qubits k, evenMask s = a := by
  let s := Fin.init a
  have hSum : dotBits s s + a (Fin.last k) = false := by
    simp only [dotBits, Fin.sum_univ_castSucc, Bool.and_self] at h
    simpa only [s, Fin.init, dotBits, Bool.and_self] using h
  have hSame (u v : Bool) (h : u + v = false) : u = v := by
    cases u <;> cases v <;> simp_all
  exact ⟨s, by unfold evenMask; rw [hSame _ _ hSum]; exact Fin.snoc_init_self a⟩

private def cvqcPrivate4_productTrial (x z y : Axis) (a : Qubits 9) (j : Fin 3) : Trial 9 :=
  productRelation x z y a (j != 2) (j == 1)

private def cvqcPrivate4_productExpected (a : Qubits 9) (j : Fin 3) (r : Str) : Bool :=
  if j = 0 then r.getD 0 false else if j = 1 then r.getD 1 false else
    xor (xor (r.getD 0 false) (r.getD 1 false)) (productSign a)

private theorem cvqcPrivate4_productTrial_first (x z y : Axis) (a : Qubits 9) (j : Fin 3) :
    (cvqcPrivate4_productTrial x z y a j).first = (cvqcPrivate4_productTrial x z y a 0).first := by
  fin_cases j <;> rfl

private theorem cvqcPrivate4_productTrial_second (x z y : Axis) (a : Qubits 9) (j : Fin 3) :
    (cvqcPrivate4_productTrial x z y a j).second = .basis (.pure (![x, z, y] j)) := by
  fin_cases j <;> rfl

private theorem cvqcPrivate4_productTrial_report_check (x z y : Axis) (a : Qubits 9) (j : Fin 3) (lab raw : Str)
    (h : (cvqcPrivate4_productTrial x z y a j).acceptsReport lab raw = true) :
    dotBits (fun i => raw.getD i.val false) a = cvqcPrivate4_productExpected a j lab := by
  let d := dotBits (fun i : Fin 9 => (raw.take 9).getD i.val false) a
  have hd : d = dotBits (fun i => raw.getD i.val false) a := by
    unfold d
    rw [show (fun i : Fin 9 => (raw.take 9).getD i.val false) = (fun i => raw.getD i.val false) from
      funext (fun i => reportPrefix_getD raw i.val 9 i.isLt)]
  rw [← hd]
  unfold Trial.acceptsReport at h
  rw [Trial.accepts, Bool.and_eq_true] at h
  have hc := h.2
  have hLab₀ := reportPrefix_getD lab 0 2 (by decide)
  have hLab₁ := reportPrefix_getD lab 1 2 (by decide)
  fin_cases j
  · have hh := (beq_iff_eq.mp (show ((lab.take 2).getD 0 false == d) = true from hc)).symm
    rwa [hLab₀] at hh
  · have hh := (beq_iff_eq.mp (show ((lab.take 2).getD 1 false == d) = true from hc)).symm
    rwa [hLab₁] at hh
  · have hp : xor d (productSign a) = xor ((lab.take 2).getD 0 false) ((lab.take 2).getD 1 false) := beq_iff_eq.mp hc
    rw [hLab₀, hLab₁] at hp
    have hSolve (u v t : Bool) (h : xor u t = v) : u = xor v t := by
      cases u <;> cases v <;> cases t <;> simp_all
    exact hSolve _ _ _ hp

/-- The three literal comparisons of Protocol 8 bound the signed product
of the two complete-report observables on any framed source question. -/
theorem evenProduct_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (x z y : Axis) (a : Qubits 9)
    (hLoss : ∀ j, let ψ := runLayered prep (zeroState n)
      bornWeight ψ - ((cvqcPrivate4_productTrial x z y a j).questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η) :
    sourceQuestionError S κ L first prep q
      (pauliBasisMatrix B x a * pauliBasisMatrix B z a - answerSign (productSign a) • pauliBasisMatrix B y a) ≤
      48 * ε + 4 * η := by
  let T := cvqcPrivate4_productTrial x z y a
  let A : Fin 3 → Axis := ![x, z, y]
  let d := productSign a
  let c := (T 0).first
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first (c.fixedCode ℓ) ψ
  let lab (r : R) := decodedLabel S κ L ℓ r (c.fixedCode ℓ) decode
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  let U (j : Fin 3) := pauliBasisMatrix B (A j) a
  let miss (j : Fin 3) (r : R) := bornWeight ((1 - B.responseEffect (T j).second.code
    (fun v => decide (read v = cvqcPrivate4_productExpected a j (lab r)))) *ᵥ φ r)
  have hc : c.jointSize ≤ 3 := by change 2 ≤ 3; decide
  have hLen : (c.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length c hc
  have hMiss (j : Fin 3) : (∑ r, miss j r) ≤ ε := by
    let err (t : Question 9) : ℝ :=
      let w := (t.fixedCode ℓ).length
      ∑ r : CompiledCHSHRecord S κ L w first.outW.length,
        bornWeight ((1 - B.responseEffect (T j).second.code
          (fun v => decide (read v = cvqcPrivate4_productExpected a j (decodedLabel S κ L w r (t.fixedCode ℓ) decode)))) *ᵥ
          compiledCHSHFirstState S κ L w first (t.fixedCode ℓ) ψ r)
    have h := fixedTrial_mismatch_defect_le (T j) S κ L ℓ first B ψ decode
      (fun s t => decide (read t = cvqcPrivate4_productExpected a j s))
      (fun s t h => decide_eq_true ((reportMask_parity_eq_dot a t hOut).trans (cvqcPrivate4_productTrial_report_check x z y a j s t h)))
    change err (T j).first ≤ _ at h
    rw [show (T j).first = c from cvqcPrivate4_productTrial_first x z y a j] at h
    unfold err at h
    rw [hLen] at h
    exact h.trans (hLoss j)
  have hEigen (j : Fin 3) (r : R) :
      bornWeight (U j *ᵥ φ r - answerSign (cvqcPrivate4_productExpected a j (lab r)) • φ r) = 4 * miss j r := by
    unfold miss
    rw [cvqcPrivate4_productTrial_second]
    exact B.responseSign_bit_branch_defect _ _ _ _
  let M := U 0 * U 1 - answerSign d • U 2
  have hLocal (r : R) : bornWeight (M *ᵥ φ r) ≤ 16 * (miss 0 r + miss 1 r + miss 2 r) := by
    let p (j : Fin 3) := cvqcPrivate4_productExpected a j (lab r)
    have hParity : xor (xor (p 0) (p 1)) (p 2) = d := by
      change xor (xor ((lab r).getD 0 false) ((lab r).getD 1 false))
        (xor (xor ((lab r).getD 0 false) ((lab r).getD 1 false)) d) = d
      cases d <;> cases (lab r).getD 0 false <;> cases (lab r).getD 1 false <;> rfl
    have h := signedConstraint_branch (U 0) (U 1) (U 2) (pauliBasisMatrix_isometry _ _ _) _ _ _ _ hParity (φ r)
    change bornWeight (M *ᵥ φ r) ≤ _ at h
    dsimp only [p] at h
    rw [hEigen, hEigen, hEigen] at h
    linarith
  have hAll : sourceQuestionError S κ L first prep c M ≤ 48 * ε := by
    have h := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hLocal r
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    change (∑ r, bornWeight (M *ᵥ φ r)) ≤ _
    linarith [hMiss 0, hMiss 1, hMiss 2]
  let W (j : Fin 3) := pauliBasisWord B (A j) a
  let u := W 1 ++ W 0
  let v := W 2 ++ if d then nativeNegation wire else []
  have hApp (t s : Layered n) (f : QState n) : runLayered (t ++ s) f = runLayered s (runLayered t f) :=
    List.foldl_append
  have hW (j : Fin 3) (f : QState n) : runLayered (W j) f = U j *ᵥ f := pauliBasisWord_run _ _ _ _
  have hRun (f : QState n) : runLayered u f - runLayered v f = M *ᵥ f := by
    simp only [u, v, M, hApp, hW, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    cases h : d
    · simp [answerSign, runLayered]
    · simp [answerSign, nativeNegation_run]
  have hSize : numInstr u + numInstr v ≤ largeParityGateBudget B := by
    have hWSize (j : Fin 3) : numInstr (W j) ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length :=
      pauliBasisWord_numInstr_le _ _ _
    have h₀ := hWSize 0
    have h₁ := hWSize 1
    have h₂ := hWSize 2
    have hn : numInstr (if d then nativeNegation wire else []) ≤ 6 := by cases d <;> simp [numInstr, nativeNegation]
    have hAppN (t s : Layered n) : numInstr (t ++ s) = numInstr t + numInstr s := by simp [numInstr]
    simp only [u, v, hAppN, largeParityGateBudget, magicSquareGateBudget]
    omega
  let pair : Bool → Question 9 := fun b => if b then c else q
  have hPair (b : Bool) : (pair b).jointSize ≤ 3 := by cases b <;> assumption
  have hHide' := hHide pair hPair u v hSize
  have hError (t : Question 9) : encryptedDifferenceMass S κ L ℓ first prep u v (t.fixedCode ℓ) =
      sourceQuestionError S κ L first prep t M := by
    simp only [framedDifferenceMass_eq, hRun, sourceQuestionError]
    rfl
  change |encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep u v (c.fixedCode ℓ)| ≤ 4 * η at hHide'
  rw [hError, hError] at hHide'
  change sourceQuestionError S κ L first prep q M ≤ _
  linarith [(abs_le.mp hHide').2]

/-- Both even product families are certified by the original sampled score. -/
theorem evenProduct_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (a : Qubits 9) (hEven : dotBits a a = false) :
    let x := if group then G else X
    let y := if group then F else Y
    sourceQuestionError S κ L first prep q
      (pauliBasisMatrix B x a * pauliBasisMatrix B Z a - answerSign (productSign a) • pauliBasisMatrix B y a) ≤
      48 * sourceLocalLoss bits ε η + 4 * η := by
  obtain ⟨s, hs⟩ := evenMask_onto a hEven
  subst a
  apply evenProduct_error_of_hiding S κ L first B prep decode (sourceLocalLoss bits ε η) η wire hOut q hFit
    (if group then G else X) Z (if group then F else Y) (evenMask s) _ hHide
  intro j
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  obtain ⟨c, hc, he⟩ := sourceTrial_evenProduct (sampleSourceCoins 0 (fun i => i.elim0)) group s (j != 2) (j == 1)
    false false
  exact ⟨c, by rw [hc]; decide, by simpa only [wrapConsistency, if_false, Bool.false_eq_true, cvqcPrivate4_productTrial] using he⟩

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestParityConsistency


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate5_bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)
private abbrev cvqcPrivate5_dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

theorem parityWithAux_square (w : Basis 9) (m : Qubits 9) :
    parityWithAux w m * parityWithAux w m = 1 := by
  let C := Steane.embedCircuit cvqcPrivate5_bankPrefix [parityWord (w, m)]
  have hC : nativeSeedMatrix (Nat.le_refl 11) C = parityWithAux w m := parityWithAux_matrix_native w m
  have h := nativeSeedMatrix_isometry (Nat.le_refl 11) C
  rwa [hC, parityWithAux_hermitian w m] at h

/-- The projected data-space operator for a native parity report. -/
def parityProjector (w : Basis 9) (m : Qubits 9) (s : Bool) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  (2 : ℂ)⁻¹ • (1 + answerSign s • parityWithAux w m)

theorem parityProjector_hermitian (w : Basis 9) (m : Qubits 9) (s : Bool) :
    (parityProjector w m s)ᴴ = parityProjector w m s := by
  cases s <;> simp [parityProjector, answerSign, Matrix.conjTranspose_smul, parityWithAux_hermitian]

theorem parityProjector_orthogonal (w : Basis 9) (m : Qubits 9) (a b : Bool) (hn : a ≠ b) :
    parityProjector w m a * parityProjector w m b = 0 := by
  let P := parityWithAux w m
  have hSq : P * P = 1 := parityWithAux_square w m
  have hPlus : (1 + P) * (1 + -P) = 0 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, hSq]
    abel
  have hMinus : (1 + -P) * (1 + P) = 0 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, hSq]
    abel
  dsimp only [P] at hPlus hMinus
  cases a <;> cases b <;> try contradiction
  · simp only [parityProjector, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
      Matrix.smul_mul, Matrix.mul_smul, hPlus, smul_zero]
  · simp only [parityProjector, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
      Matrix.smul_mul, Matrix.mul_smul, hMinus, smul_zero]

def cleanParityReport (x : Qubits secondBodyWidth) : Prop :=
  ∀ j : Fin secondBodyWidth, 11 ≤ j.val → Function.update x parityProbe.control false j = false

private theorem cvqcPrivate5_read_reset (x : Qubits secondBodyWidth) :
    Function.update x parityProbe.control false ∘ cvqcPrivate5_dataPrefix = x ∘ cvqcPrivate5_dataPrefix := by
  funext j
  have hj : cvqcPrivate5_dataPrefix j ≠ parityProbe.control := by
    intro he
    have hv := congrArg Fin.val he
    change j.val = 12 at hv
    have hi := j.isLt
    omega
  exact Function.update_of_ne hj false x

theorem parityProbe_seed_matrix (w : Basis 9) (m : Qubits 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (wordMeasurement parityProbe (observableWord (parityLabel w m))) x i =
      if cleanParityReport x then parityProjector w m (x parityProbe.control) (x ∘ cvqcPrivate5_dataPrefix) i else 0 := by
  let y := Function.update x parityProbe.control false
  rw [wordMeasurement_seed_entry basisBodyFit parityProbe (by decide) (by decide)]
  by_cases hs : x parityProbe.scratch = true
  · have hClean : ¬cleanParityReport x := by
      intro hh
      have he := hh parityProbe.scratch (by decide)
      rw [Function.update_of_ne parityProbe.distinct.symm, hs] at he
      exact Bool.noConfusion he
    rw [if_pos hs, if_neg hClean]
  · rw [if_neg hs]
    change (nativeSeedMatrix basisBodyFit [] y i +
      answerSign (x parityProbe.control) * nativeSeedMatrix basisBodyFit
        [(observableWord (parityLabel w m)).map (Steane.embedInstr parityProbe.data)] y i) / 2 = _
    rw [nativeSeedMatrix_apply basisBodyFit [] y i, placed_parity_coefficient w m y i]
    change (auxiliarySeed basisBodyFit (Pi.single i 1) y +
      answerSign (x parityProbe.control) * auxiliarySeed basisBodyFit (fun z => parityWithAux w m z i) y) / 2 = _
    by_cases hClean : cleanParityReport x
    · rw [if_pos hClean]
      have hA : auxiliarySeed basisBodyFit (Pi.single i 1) y =
          (Pi.single i 1 : QState 11) (y ∘ cvqcPrivate5_dataPrefix) := if_pos hClean
      have hB : auxiliarySeed basisBodyFit (fun z => parityWithAux w m z i) y =
          parityWithAux w m (y ∘ cvqcPrivate5_dataPrefix) i := if_pos hClean
      rw [hA, hB, show y ∘ cvqcPrivate5_dataPrefix = x ∘ cvqcPrivate5_dataPrefix from cvqcPrivate5_read_reset x]
      have hId (a : Qubits 11) : (Pi.single i 1 : QState 11) a = (1 : Matrix (Qubits 11) (Qubits 11) ℂ) a i := by
        by_cases hi : a = i
        · subst a
          simp
        · rw [Pi.single_eq_of_ne hi, Matrix.one_apply_ne hi]
      rw [hId, parityProjector]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    · have hA : auxiliarySeed basisBodyFit (Pi.single i 1) y = 0 := if_neg hClean
      have hB : auxiliarySeed basisBodyFit (fun z => parityWithAux w m z i) y = 0 := if_neg hClean
      rw [if_neg hClean, hA, hB, mul_zero, add_zero, zero_div]

private theorem cvqcPrivate5_parityProbe_agrees (w : Basis 9) (m : Qubits 9) (x y : Qubits secondBodyWidth)
    (h : x parityProbe.control ≠ y parityProbe.control) :
    let U := nativeSeedMatrix basisBodyFit (wordMeasurement parityProbe (observableWord (parityLabel w m)))
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11) U U y x = 0 := by
  dsimp only
  rw [eprOutput_apply]
  simp_rw [parityProbe_seed_matrix w m]
  by_cases hx : cleanParityReport x
  · by_cases hy : cleanParityReport y
    · simp only [if_pos hx, if_pos hy]
      have H (i : Qubits 11) :
          star (parityProjector w m (x parityProbe.control) (x ∘ cvqcPrivate5_dataPrefix) i) =
            parityProjector w m (x parityProbe.control) i (x ∘ cvqcPrivate5_dataPrefix) :=
        congrFun (congrFun (parityProjector_hermitian w m (x parityProbe.control)) i) _
      simp_rw [H]
      rw [← Matrix.mul_apply, parityProjector_orthogonal w m _ _ h.symm, Matrix.zero_apply, mul_zero]
    · simp only [if_neg hy, zero_mul, Finset.sum_const_zero, mul_zero]
  · simp only [if_neg hx, star_zero, mul_zero, Finset.sum_const_zero]

private def cvqcPrivate5_sameParityTrial (w : Basis 9) (m : Qubits 9) : Trial 9 :=
  ⟨.small (parityLabel w m), .small (parityLabel w m), fun a b => a == b⟩

private theorem cvqcPrivate5_sameParity_accept (w : Basis 9) (m : Qubits 9) (x y : Qubits secondBodyWidth)
    (h : x parityProbe.control = y parityProbe.control) :
    (cvqcPrivate5_sameParityTrial w m).acceptsReport (bodyReport x) (bodyReport y) = true := by
  have hRead (x : Qubits secondBodyWidth) : (bodyReport x).take 1 = [x parityProbe.control] := by
    change (List.ofFn (x ∘ secondLayout.report)).take 1 = _
    rw [List.ofFn_succ, List.take_succ_cons, List.take_zero]
    rfl
  change (cvqcPrivate5_sameParityTrial w m).accepts ((bodyReport x).take 1) ((bodyReport y).take 1) = true
  rw [hRead, hRead, h]
  simp [Trial.accepts, cvqcPrivate5_sameParityTrial, Question.answerBits]

/-- Either marginal of a single-parity consistency trial has perfect
agreement with its actual native conjugate on the shared source. -/
theorem idealSameParity_perfect (w : Basis 9) (m : Qubits 9) (h : (cvqcPrivate5_sameParityTrial w m).WithinFrame) :
    idealSourceTrialScore (cvqcPrivate5_sameParityTrial w m) h = 1 := by
  let A := wordMeasurement parityProbe (observableWord (parityLabel w m))
  let U := nativeSeedMatrix basisBodyFit A
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  let q := cvqcPrivate5_sameParityTrial w m
  have hFirst : questionCircuit secondLayout q.first (secondQuestion_fits _ h.1).1 = A :=
    probe_for_parity w m _
  have hSecond : questionCircuit secondLayout q.second (secondQuestion_fits _ h.2).1 = A :=
    probe_for_parity w m _
  unfold idealSourceTrialScore
  rw [hFirst, hSecond, ← nativePair_mass A A]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if q.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U U y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U U y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : q.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U U y x = 0 := cvqcPrivate5_parityProbe_agrees w m x y (fun h => hAccept (cvqcPrivate5_sameParity_accept w m x y h))
    simp [hz]

theorem idealSmallLarge_wrapper_perfect (w : Basis 9) (m : Qubits 9) (s t : Bool)
    (h : (wrapConsistency (smallLarge w m) s t).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (smallLarge w m) s t) h = 1 := by
  cases s
  · exact idealSmallLarge_perfect w m h
  · cases t
    · exact idealSameParity_perfect w m h
    · exact idealEqualBasis_perfect w h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMixedParitySoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def mixedParityMatrix {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  B.responseSign (Question.basis (.mixed axes)).code (parityReport ((reportMask (w := B.outW.length) a).map Fin.val))

def mixedParityWord {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) : Layered n :=
  B.nativeParityReflection (Question.basis (.mixed axes)).code (reportMask a)

theorem mixedParityWord_run {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) (z : QState n) :
    runLayered (mixedParityWord B axes a) z = mixedParityMatrix B axes a *ᵥ z := B.nativeParityReflection_run _ _ _

theorem mixedParityWord_numInstr_le {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) :
    numInstr (mixedParityWord B axes a) ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := by
  have h := B.nativeParityReflection_numInstr_le (Question.basis (.mixed axes)).code (reportMask a)
  have hl : (reportMask (w := B.outW.length) a).length ≤ B.outW.length := by
    unfold reportMask
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange B.outW.length)
  unfold mixedParityWord
  omega

theorem mixedParityMatrix_isometry {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) :
    (mixedParityMatrix B axes a)ᴴ * mixedParityMatrix B axes a = 1 := by
  unfold mixedParityMatrix
  rw [B.responseSign_hermitian, B.responseSign_square]

theorem mixedParityMatrix_xor {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a b : Qubits 9) :
    mixedParityMatrix B axes a * mixedParityMatrix B axes b = mixedParityMatrix B axes (fun i => xor (a i) (b i)) := by
  unfold mixedParityMatrix
  rw [B.responseSign_mul_xor]
  congr 1
  funext r
  exact (reportMask_parity_xor (w := B.outW.length) a b r).symm

private theorem cvqcPrivate6_mixedBasis_accepted_parity (W : Axis) (axes : Fin 9 → Axis) (a : Qubits 9)
    (hMask : ∀ i, a i = true → axes i = W) (u v : Str)
    (h : (mixedBasis W axes).acceptsReport u v = true) :
    dotBits (fun i => v.getD i.val false) a = dotBits (fun i => u.getD i.val false) a := by
  have h' : (mixedBasis W axes).accepts (u.take 9) (v.take 9) = true := h
  have eq := (mixedBasis_check W axes _ _).mp h'
  unfold dotBits
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a i
  · simp
  · have hEq := eq.2.2 i (hMask i ha)
    change (u.take 9).getD i.val false = (v.take 9).getD i.val false at hEq
    rw [reportPrefix_getD u i.val 9 i.isLt, reportPrefix_getD v i.val 9 i.isLt] at hEq
    exact congrArg (fun b => b && true) hEq.symm

private theorem cvqcPrivate6_mixedBasis_self_parity (W : Axis) (axes : Fin 9 → Axis) (a : Qubits 9) (u v : Str)
    (h : (wrapConsistency (mixedBasis W axes) true false).acceptsReport u v = true) :
    dotBits (fun i => v.getD i.val false) a = dotBits (fun i => u.getD i.val false) a := by
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  have he : v.take 9 = u.take 9 := (beq_iff_eq.mp h.2).symm
  have hc (i : Fin 9) : v.getD i.val false = u.getD i.val false :=
    (reportPrefix_getD v i.val 9 i.isLt).symm.trans
      ((congrArg (fun r : Str => r.getD i.val false) he).trans (reportPrefix_getD u i.val 9 i.isLt))
  rw [funext hc]

/-- Every full-report parity on coordinates sharing one axis agrees
between the literal pure and mixed measurements. -/
theorem mixedParity_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (W : Axis) (axes : Fin 9 → Axis) (a : Qubits 9) (hMask : ∀ i, a i = true → axes i = W) :
    sourceQuestionError S κ L first prep q (pauliBasisMatrix B W a - mixedParityMatrix B axes a) ≤
      16 * sourceLocalLoss bits ε η + 4 * η := by
  let T := mixedBasis W axes
  let ψ := runLayered prep (zeroState n)
  let ℓ := Question.frameWidth 9
  let δ := sourceLocalLoss bits ε η
  let m := reportMask (w := B.outW.length) a
  let read := parityReport (m.map Fin.val)
  have hLoss (sel : Bool) :
      bornWeight ψ - ((wrapConsistency T sel false).questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    let seed := sampleSourceCoins 0 (fun i => i.elim0)
    let c : SourceTestCoins := { seed with item := 5, pureAxis := W, mixed := axes, consistent := sel, secondMarginal := false }
    exact ⟨c, by change (5 : Fin 6) ≠ 4; decide, rfl⟩
  have hRead (r : Str) : read r = dotBits (fun i => r.getD i.val false) a := reportMask_parity_eq_dot a r hOut
  have hSizes : numInstr (B.nativeParityReflection T.first.code m) + numInstr (B.nativeParityReflection T.second.code m) ≤
      largeParityGateBudget B := by
    have hM : m.length ≤ B.outW.length := by
      unfold m reportMask
      simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange B.outW.length)
    have h₀ := B.nativeParityReflection_numInstr_le T.first.code m
    have h₁ := B.nativeParityReflection_numInstr_le T.second.code m
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  exact sourceCrossConsistency_of_hiding S κ L first B prep decode T δ η (largeParityGateBudget B) q hFit
    (by change 0 ≤ 3; decide) m m
    (fun u v h => (hRead v).trans ((cvqcPrivate6_mixedBasis_self_parity W axes a u v h).trans (hRead u).symm))
    (fun u v h => (hRead v).trans ((cvqcPrivate6_mixedBasis_accepted_parity W axes a hMask u v h).trans (hRead u).symm))
    (hLoss true) (hLoss false) hSizes hHide

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeObservablePlacement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate7_activeFit : 11 ≤ observableWidth := by decide
private abbrev cvqcPrivate7_dataPrefix : Fin 11 ↪ Fin observableWidth := Fin.castLEEmb cvqcPrivate7_activeFit

private theorem cvqcPrivate7_above_active (u : Fin observableWidth) (h : 11 ≤ u.val) : u = conjugationScratch := by
  apply Fin.ext
  change u.val = 11
  have hu := u.isLt
  change u.val < 12 at hu
  omega

private theorem cvqcPrivate7_off_scratch : ¬∃ j, cvqcPrivate7_dataPrefix j = conjugationScratch := by
  rintro ⟨j, hj⟩
  have he := congrArg Fin.val hj
  change j.val = 11 at he
  have hl := j.isLt
  omega

private theorem cvqcPrivate7_replace_seeded_word {n : ℕ} (e : Fin observableWidth ↪ Fin n)
    (x : Qubits n) (hx : x (e conjugationScratch) = false) (a : Qubits 11) :
    Steane.replaceBits e x (auxiliaryBasis cvqcPrivate7_activeFit a) = Steane.replaceBits (cvqcPrivate7_dataPrefix.trans e) x a := by
  funext j
  by_cases hj : ∃ t, e t = j
  · obtain ⟨t, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    by_cases ht : t.val < 11
    · let i : Fin 11 := ⟨t.val, ht⟩
      have hi : cvqcPrivate7_dataPrefix i = t := Fin.ext rfl
      change auxiliaryBasis cvqcPrivate7_activeFit a t = Steane.replaceBits (cvqcPrivate7_dataPrefix.trans e) x a (e t)
      rw [← hi]
      exact (Steane.replaceBits_inside cvqcPrivate7_dataPrefix (fun _ => false) a i).trans
        (Steane.replaceBits_inside (cvqcPrivate7_dataPrefix.trans e) x a i).symm
    · have hh : t = conjugationScratch := cvqcPrivate7_above_active t (by omega)
      subst t
      have hOff : ¬∃ i, (cvqcPrivate7_dataPrefix.trans e) i = e conjugationScratch :=
        fun ⟨i, hi⟩ => cvqcPrivate7_off_scratch ⟨i, e.injective hi⟩
      rw [auxiliaryBasis_clean _ _ _ (by decide : 11 ≤ conjugationScratch.val),
        Steane.replaceBits_outside _ _ _ _ hOff, hx]
  · have hOff : ¬∃ i, (cvqcPrivate7_dataPrefix.trans e) i = j := fun ⟨i, hi⟩ => hj ⟨cvqcPrivate7_dataPrefix i, hi⟩
    rw [Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hOff]

/-- A placed native observable consumes no neighboring report or protocol
wire. On every fixed spectator sector it acts by its compressed matrix
and returns the internal scratch bit to zero. -/
theorem placedObservable_run {n : ℕ} (e : Fin observableWidth ↪ Fin n) (q : Observable 9)
    (ψ : QState n) (hClean : ∀ x, x (e conjugationScratch) = true → ψ x = 0) (x : Qubits n) :
    let d := cvqcPrivate7_dataPrefix.trans e
    runLayer ((observableWord q).map (Steane.embedInstr e)) ψ x =
      if x (e conjugationScratch) then 0 else
        (observableMatrix q *ᵥ (fun a => ψ (Steane.replaceBits d x a))) (x ∘ d) := by
  let d := cvqcPrivate7_dataPrefix.trans e
  let φ := fun a : Qubits 11 => ψ (Steane.replaceBits e x (auxiliaryBasis cvqcPrivate7_activeFit a))
  have hSeed : (fun y => ψ (Steane.replaceBits e x y)) = auxiliarySeed cvqcPrivate7_activeFit φ := by
    funext y
    by_cases hy : y conjugationScratch = true
    · have hY : ψ (Steane.replaceBits e x y) = 0 := by
        apply hClean
        rw [Steane.replaceBits_inside, hy]
      have hOut : auxiliarySeed cvqcPrivate7_activeFit φ y = 0 := by
        apply if_neg
        intro hz
        exact Bool.noConfusion ((hz conjugationScratch (by decide)).symm.trans hy)
      rw [hY, hOut]
    · have hReady (j : Fin observableWidth) (hj : 11 ≤ j.val) : y j = false := by
        rw [cvqcPrivate7_above_active j hj]
        exact Bool.eq_false_of_not_eq_true hy
      have hOut : auxiliarySeed cvqcPrivate7_activeFit φ y = φ (y ∘ cvqcPrivate7_dataPrefix) := if_pos hReady
      rw [hOut]
      unfold φ
      rw [auxiliaryBasis_of_clean cvqcPrivate7_activeFit y hReady]
  change runLayered (Steane.embedCircuit e [observableWord q]) ψ x = _
  rw [Steane.runEmbedded_apply, hSeed]
  change runLayer (observableWord q) (auxiliarySeed cvqcPrivate7_activeFit φ) (x ∘ e) = _
  rw [observableMatrix_run]
  cases hX : x (e conjugationScratch)
  · have hReady (j : Fin observableWidth) (hj : 11 ≤ j.val) : (x ∘ e) j = false := by
      rw [cvqcPrivate7_above_active j hj]
      exact hX
    have hOut : auxiliarySeed cvqcPrivate7_activeFit (observableMatrix q *ᵥ φ) (x ∘ e) =
        (observableMatrix q *ᵥ φ) ((x ∘ e) ∘ cvqcPrivate7_dataPrefix) := if_pos hReady
    rw [hOut]
    have hφ : φ = fun a => ψ (Steane.replaceBits d x a) := by
      funext a
      exact congrArg ψ (cvqcPrivate7_replace_seeded_word e x hX a)
    rw [hφ]
    rfl
  · simp only [if_true]
    apply if_neg
    intro h
    exact Bool.noConfusion ((h conjugationScratch (by decide)).symm.trans hX)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNParitySuffix


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- A source triple, an axis index in that triple, and its parity mask. -/
abbrev TestedParity := Bool × Fin 3 × Qubits 9

def TestedParity.factor (p : TestedParity) : ParityFactor :=
  (sourceAxes p.1 p.2.1, p.2.2)

/-- Switching a native comparison through a finite sequence of tested
reflections. Each right multiplication uses the corresponding pure-basis
marginal of the sampled test. -/
theorem largeParity_suffix_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (xs : List TestedParity) (u v : Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ ψ, runLayered u ψ - runLayered v ψ = D *ᵥ ψ)
    (hSize : numInstr u + numInstr v + 2 * xs.length * parityFactorBudget B ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    let k : ℝ := (2 : ℝ)^xs.length
    let loss := 32 * sourceLocalLoss bits ε η + 12 * η
    E (D * largeParityProduct B (xs.map TestedParity.factor)) ≤ k * E D + (k - 1) * loss := by
  let E := sourceQuestionError S κ L first prep q
  let loss := 32 * sourceLocalLoss bits ε η + 12 * η
  induction xs generalizing u v D with
  | nil => simp [largeParityProduct]
  | cons p xs ih =>
    obtain ⟨group, i, a⟩ := p
    let w := pauliBasisWord B (sourceAxes group i) a
    let A := pauliBasisMatrix B (sourceAxes group i) a
    have hw : numInstr w ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    have hc : numInstr u + numInstr v + 2 * xs.length * parityFactorBudget B +
        2 * parityFactorBudget B ≤ gates := by
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_assoc] using hSize
    have hFirst : E (D * A) ≤ 2 * E D + loss := by
      have h := largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit
        group i a u v D hD (by change numInstr u + numInstr v + 2 * numInstr w ≤ gates; omega)
      simpa only [A, E, loss, add_assoc] using h
    have hApp (p r : Layered n) (ψ : QState n) :
        runLayered (p ++ r) ψ = runLayered r (runLayered p ψ) := List.foldl_append
    have hFirstRun (ψ : QState n) : runLayered (w ++ u) ψ - runLayered (w ++ v) ψ = (D * A) *ᵥ ψ := by
      simp only [hApp, w, pauliBasisWord_run, hD, Matrix.mulVec_mulVec, A]
    have hRestSize : numInstr (w ++ u) + numInstr (w ++ v) + 2 * xs.length * parityFactorBudget B ≤ gates := by
      simp only [show ∀ a b : Layered n, numInstr (a ++ b) = numInstr a + numInstr b from by simp [numInstr]]
      omega
    have hRest := ih (w ++ u) (w ++ v) (D * A) hFirstRun hRestSize
    let k : ℝ := (2 : ℝ)^xs.length
    let V := largeParityProduct B (xs.map TestedParity.factor)
    change E ((D * A) * V) ≤ k * E (D * A) + (k - 1) * loss at hRest
    change E (D * (A * V)) ≤ _ * E D + (_ - 1) * loss
    rw [← Matrix.mul_assoc]
    calc
      _ ≤ k * E (D * A) + (k - 1) * loss := hRest
      _ ≤ k * (2 * E D + loss) + (k - 1) * loss :=
        add_le_add (mul_le_mul_of_nonneg_left hFirst (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) le_rfl
      _ = _ := by simp only [List.length_cons, pow_succ, k]; ring

/-- The finite suffix estimate for a difference of two signed parity products
implemented by their actual native parity words and optional sign gate. -/
theorem largeParity_product_suffix_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (us vs : List ParityFactor) (sign : Bool) (xs : List TestedParity)
    (hSize : (us.length + vs.length + 2 * xs.length) * parityFactorBudget B + 6 ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    let D := largeParityProduct B us - answerSign sign • largeParityProduct B vs
    let k : ℝ := (2 : ℝ)^xs.length
    let loss := 32 * sourceLocalLoss bits ε η + 12 * η
    E (D * largeParityProduct B (xs.map TestedParity.factor)) ≤ k * E D + (k - 1) * loss := by
  let D := largeParityProduct B us - answerSign sign • largeParityProduct B vs
  let u := largeParityProductWord B us
  let v := largeParityProductWord B vs ++ if sign then nativeNegation wire else []
  have hApp (a b : Layered n) (ψ : QState n) :
      runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
  have hD (ψ : QState n) : runLayered u ψ - runLayered v ψ = D *ᵥ ψ := by
    simp only [D, u, v, hApp, largeParityProductWord_run, Matrix.smul_mulVec, Matrix.sub_mulVec]
    cases sign
    · simp [answerSign, runLayered]
    · simp [answerSign, nativeNegation_run]
  have hu : numInstr u ≤ us.length * parityFactorBudget B := largeParityProductWord_numInstr_le _ _
  have hv : numInstr v ≤ vs.length * parityFactorBudget B + 6 := by
    have hn : numInstr (if sign then nativeNegation wire else []) ≤ 6 := by
      cases sign <;> simp [numInstr, nativeNegation]
    have hy := largeParityProductWord_numInstr_le B vs
    simp only [v, show ∀ a b : Layered n, numInstr (a ++ b) = numInstr a + numInstr b from by simp [numInstr]]
    omega
  apply largeParity_suffix_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit
    xs u v D hD
  simp only [Nat.add_mul] at hSize
  omega

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPauliGenerators


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem pauliBasisMatrix_zero {n k : ℕ} (B : RoundStep n) (W : Axis) :
    pauliBasisMatrix B W (fun _ : Fin k => false) = 1 := by
  have hMask : reportMask (w := B.outW.length) (fun _ : Fin k => false) = [] := by
    unfold reportMask
    simp
  unfold pauliBasisMatrix
  rw [hMask]
  change B.responseSign (pureBasisCode k W) (fun _ => false) = 1
  simp [RoundStep.responseSign, RoundStep.responseEffect]

theorem pauliPhasePower_zero {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    pauliPhasePower B j 0 = 1 := by
  have h₀ : (0 : ZMod 4).val.testBit 0 = false := by decide
  have h₁ : (0 : ZMod 4).val.testBit 1 = false := by decide
  simp [pauliPhasePower, h₀, h₁, answerSign]

theorem compiledPauliMatrix_zWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (a : Qubits k) :
    compiledPauliMatrix B j (ExtendedPauli.zWord a) = pauliBasisMatrix B Z a := by
  simp [compiledPauliMatrix, pauliNormalMatrix, ExtendedPauli.zWord, pauliPhasePower_zero, pauliBasisMatrix_zero]

/-- Right multiplication by the exact linear Z family has zero
representation defect in the physical normal form. -/
theorem compiledPauliMatrix_mul_zWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) (a : Qubits k) :
    compiledPauliMatrix B j g * compiledPauliMatrix B j (ExtendedPauli.zWord a) =
      compiledPauliMatrix B j (g * ExtendedPauli.zWord a) := by
  have hPhase : (g * ExtendedPauli.zWord a).phase = g.phase := by
    simp [ExtendedPauli.zWord, ExtendedPauliLetter.phaseTwist]
  have hX : (fun i => ((g * ExtendedPauli.zWord a).word i).x) = (fun i => (g.word i).x) := by
    funext i
    simp [ExtendedPauli.zWord, ExtendedPauliLetter.product]
  have hG : (fun i => ((g * ExtendedPauli.zWord a).word i).g) = (fun i => (g.word i).g) := by
    funext i
    simp [ExtendedPauli.zWord, ExtendedPauliLetter.product]
  have hZ : (fun i => ((g * ExtendedPauli.zWord a).word i).z) = (fun i => xor (g.word i).z (a i)) := by
    funext i
    simp [ExtendedPauli.zWord, ExtendedPauliLetter.product]
  rw [compiledPauliMatrix_zWord]
  simp only [compiledPauliMatrix, pauliNormalMatrix, hPhase, hX, hG, hZ, Matrix.mul_assoc, pauliBasisMatrix_xor]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPhaseTransfer


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def phaseTransferGateBudget {n : ℕ} (B : RoundStep n) : ℕ := 10 * parityFactorBudget B + 6

theorem phaseGateBudget_le_transfer {n : ℕ} (B : RoundStep n) :
    phaseGateBudget B ≤ phaseTransferGateBudget B := by
  unfold phaseGateBudget phaseTransferGateBudget parityFactorBudget
  omega

theorem largeParityGateBudget_le_transfer {n : ℕ} (B : RoundStep n) (hOut : 9 ≤ B.outW.length) :
    largeParityGateBudget B ≤ phaseTransferGateBudget B := by
  unfold largeParityGateBudget magicSquareGateBudget phaseTransferGateBudget parityFactorBudget
  omega

/-- The three axes in the order of Δ or its alternate form. The returned
indices refer to the original source triple. -/
def phaseAxisIndex (group : Bool) : Fin 3 → Fin 3 :=
  if group then ![1, 0, 2] else ![1, 2, 0]

theorem phaseAxisIndex_injective (group : Bool) : Function.Injective (phaseAxisIndex group) := by
  intro i j h
  cases group <;> fin_cases i <;> fin_cases j <;> first | rfl | contradiction

noncomputable def phaseTripleMatrix {n : ℕ} (B : RoundStep n) (group : Bool) (a : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let W := fun j => pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group j)) a
  W 0 * W 1 * W 2

noncomputable abbrev phaseMaskMatrix {n : ℕ} (B : RoundStep n) (a : Qubits 9) :=
  phaseTripleMatrix B false a

noncomputable abbrev alternatePhaseMaskMatrix {n : ℕ} (B : RoundStep n) (a : Qubits 9) :=
  phaseTripleMatrix B true a

theorem phaseMaskMatrix_coordinate {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    phaseMaskMatrix B (coordinateMask j) = pauliPhaseOperator B j := rfl

/-- Isolate the one mixed YX/FG comparison in the transfer from Δ to its
alternate form, with the other two terms signed commutation defects. -/
theorem phaseTransfer_expansion {n : ℕ} (B : RoundStep n) (a : Qubits 9) :
    let y := pauliBasisMatrix B Y a
    let z := pauliBasisMatrix B Z a
    let x := pauliBasisMatrix B X a
    let f := pauliBasisMatrix B F a
    let g := pauliBasisMatrix B G a
    let s := answerSign (dotBits a a)
    phaseMaskMatrix B a - alternatePhaseMaskMatrix B a =
      y * (z * x - s • (x * z)) + s • ((y * x - f * g) * z) +
        s • (f * (g * z - s • (z * g))) := by
  dsimp only
  change pauliBasisMatrix B Y a * pauliBasisMatrix B Z a * pauliBasisMatrix B X a -
    pauliBasisMatrix B F a * pauliBasisMatrix B Z a * pauliBasisMatrix B G a = _
  have h : answerSign (dotBits a a) * answerSign (dotBits a a) = 1 := by
    cases dotBits a a <;> simp [answerSign]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, smul_sub, smul_smul,
    Matrix.mul_assoc, h, one_smul]
  abel

/-- Lemma 4.16's transfer between the two physical realizations of the phase,
conditional on the one mixed-basis comparison from Proposition 4.15. -/
theorem phaseTransfer_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (a : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let D := pauliBasisMatrix B Y a * pauliBasisMatrix B X a - pauliBasisMatrix B F a * pauliBasisMatrix B G a
    E (phaseMaskMatrix B a - alternatePhaseMaskMatrix B a) ≤ 8 * E D + 339584 * δ + 47408 * η := by
  let x := pauliBasisMatrix B X a
  let y := pauliBasisMatrix B Y a
  let z := pauliBasisMatrix B Z a
  let f := pauliBasisMatrix B F a
  let g := pauliBasisMatrix B G a
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let s := answerSign (dotBits a a)
  let U := z * x - s • (x * z)
  let V := g * z - s • (z * g)
  let D := y * x - f * g
  have hU : E U ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit false 2 0 (by decide) a a
  have hV : E V ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit true 2 0 (by decide) a a
  have hD : E (D * z) ≤ 2 * E D + 32 * δ + 12 * η := by
    have h := largeParity_products_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (phaseTransferGateBudget B) hHide wire hOut q hFit [(Y, a), (X, a)] [(F, a), (G, a)] false
      false false 2 2 a a (by unfold phaseTransferGateBudget; simp only [List.length_cons, List.length_nil]; omega)
    dsimp only at h
    simpa only [largeParityProduct, Matrix.mul_one, answerSign, Bool.false_eq_true, if_false, one_smul, z, D,
      show sourceAxes false 2 = Z from rfl, x, y, f, g, E, δ] using h.1
  have hSum := sourceQuestionError_add_three_le S κ L first prep q (y * U) (s • (D * z)) (s • (f * V))
  dsimp only [s] at hSum
  rw [sourceQuestionError_sign, sourceQuestionError_sign,
    sourceQuestionError_left_iso S κ L first prep q y U (pauliBasisMatrix_isometry B Y a),
    sourceQuestionError_left_iso S κ L first prep q f V (pauliBasisMatrix_isometry B F a)] at hSum
  change E (phaseMaskMatrix B a - alternatePhaseMaskMatrix B a) ≤ _
  rw [phaseTransfer_expansion]
  change E (y * U + s • (D * z) + s • (f * V)) ≤ _
  change E (y * U + s • (D * z) + s • (f * V)) ≤ 4 * (E U + E (D * z) + E V) at hSum
  linarith

/-- One or two native right insertions of the actual phase-transfer defect. -/
theorem phaseTransfer_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (a b c : Qubits 9) (group₁ group₂ : Bool) (i₁ i₂ : Fin 3) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let D := phaseMaskMatrix B a - alternatePhaseMaskMatrix B a
    let U := pauliBasisMatrix B (sourceAxes group₁ i₁) b
    let V := pauliBasisMatrix B (sourceAxes group₂ i₂) c
    E (D * U) ≤ 2 * E D + 32 * δ + 12 * η ∧
      E (D * U * V) ≤ 4 * E D + 96 * δ + 36 * η := by
  have h := largeParity_products_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
    (phaseTransferGateBudget B) hHide wire hOut q hFit [(Y, a), (Z, a), (X, a)] [(F, a), (Z, a), (G, a)] false
    group₁ group₂ i₁ i₂ b c (by exact le_rfl)
  simpa only [largeParityProduct, Matrix.mul_one, answerSign, Bool.false_eq_true, if_false, one_smul,
    show phaseMaskMatrix B a = pauliBasisMatrix B Y a * pauliBasisMatrix B Z a * pauliBasisMatrix B X a from rfl,
    show alternatePhaseMaskMatrix B a = pauliBasisMatrix B F a * pauliBasisMatrix B Z a * pauliBasisMatrix B G a from rfl,
    Matrix.mul_assoc] using h

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationSoundness


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Lemma 4.9 for each literal conjugation instance in the source sampler.
Both errors are averaged over the original encrypted first report. -/
theorem conjugationRelations_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hDiff : SourceDifferenceHiding S κ L first prep (conjugationGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) :
    let p := sourceConjugationLabels relation a b
    let A := smallAnswerMatrix B (ConjugationObservable.a.question p)
    let D := smallAnswerMatrix B (ConjugationObservable.b.question p)
    let R := smallAnswerMatrix B (ConjugationObservable.r.question p)
    let E := sourceQuestionError S κ L first prep q
    let loss := 2871232 * sourceLocalLoss bits ε η + 693512 * η
    E (R * A - D * R) ≤ loss ∧ E (A * R - R * D) ≤ loss := by
  let p := sourceConjugationLabels relation a b
  let W (o : ConjugationObservable) := smallAnswerMatrix B (o.question p)
  let A := W .a
  let B' := W .b
  let R := W .r
  let U := W .productX
  let C := W .controlled
  let X := W .controlX
  let Z := W .controlZ
  let P₀ := controlProjection Z false
  let P₁ := controlProjection Z true
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let prod := U - R * X
  let ctrl := C - (A * P₀ + B' * P₁)
  let F (x y : ConjugationObservable) := W x * W y - W y * W x
  let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
    (runLayered prep (zeroState n))
  have hPos : 0 < B.outW.length := by omega
  have hLarge : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η :=
    hDiff.mono (by unfold conjugationGateBudget; omega)
  have hMagic : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η :=
    hLarge.mono (by unfold largeParityGateBudget; omega)
  have hControl : SourceCombinationHiding S κ L first prep 3 (controlledCombinationGateCap B) η :=
    hComb.mono (by unfold controlledCombinationGateCap conjugationGateBudget; omega)
  have hIso (o : ConjugationObservable) : (W o)ᴴ * W o = 1 := smallAnswerMatrix_isometry _ _
  have hAdj (o : ConjugationObservable) : (W o)ᴴ = W o := B.responseSign_hermitian _ _
  have hSq (o : ConjugationObservable) : W o * W o = 1 := B.responseSign_square _ _
  have hp₀ : P₀ = (1 / 2 : ℂ) • (1 + Z) := by simp [P₀, controlProjection, answerSign]
  have hp₁ : P₁ = (1 / 2 : ℂ) • (1 - Z) := by simp [P₁, controlProjection, answerSign, sub_eq_add_neg]
  have hP := conjugation_control_half_projections Z (hAdj .controlZ) (hSq .controlZ)
  dsimp only at hP
  rw [← hp₀, ← hp₁] at hP
  obtain ⟨hP₀, hP₁, hP₀₂, hP₁₂, hPSum, hPSub⟩ := hP
  have hCommClause := conjugationCommutator_error_of_score S κ L bits first B prep decode ε η hChsh hScore hMagic hPos q hFit relation a b
  have hUC : E (U * C - C * U) ≤ 128 * δ + 4 * η := hCommClause 0
  have hAX : E (F .a .controlX) ≤ 128 * δ + 4 * η := hCommClause 1
  have hBX : E (F .b .controlX) ≤ 128 * δ + 4 * η := hCommClause 2
  have hRZ : E (F .r .controlZ) ≤ 128 * δ + 4 * η := hCommClause 3
  have hXZ : E (X * Z + Z * X) ≤ 5184 * δ + 704 * η :=
    conjugationControl_anticommutator_of_score S κ L bits first B prep decode ε η hChsh hScore hMagic wire hPos q hFit relation a b
  have hJoint := conjugationJointCommutator_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit relation a b
  have hAZ : E (F .a .controlZ) ≤ 640 * δ + 192 * η := hJoint false
  have hBZ : E (F .b .controlZ) ≤ 640 * δ + 192 * η := hJoint true
  have hProd : E prod ≤ 384 * δ + 112 * η :=
    productX_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit relation a b
  have hCtrl : E ctrl ≤ 1936 * δ + 528 * η :=
    controlledComparison_error_of_hiding S κ L first B prep decode δ η p.1 p.2.1 wire hOut q hFit
      (conjugateTrialLoss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b) hLarge hControl
  have hIns := conjugation_product_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hDiff hPos q hFit relation a b
  have hProdC : E (prod * C) ≤ 800 * δ + 236 * η := by
    have hs : E (prod * C) ≤ 2 * E prod + 32 * δ + 12 * η := by
      simpa only [conjugationWordMatrix, mul_one] using hIns [.productX] [.r, .controlX] (by decide) .controlled
    linarith only [hs, hProd]
  have hCtrlU : E (ctrl * U) ≤ 4000 * δ + 1104 * η := by
    have hs : E (ctrl * U) ≤ 2 * E ctrl + 128 * δ + 48 * η :=
      controlledComparison_insert_productX_of_score S κ L bits first B prep decode ε η hChsh hScore hComb wire hPos q hFit relation a b
    linarith only [hs, hCtrl]
  have hCommInsert (x y o : ConjugationObservable) :
      E (F x y * W o) ≤ 2 * E (F x y) + 32 * δ + 12 * η := by
    simpa only [conjugationWordMatrix, mul_one] using hIns [x, y] [y, x] (by change 4 ≤ 6; decide) o
  have hCommInsert₂ (x y o t : ConjugationObservable) :
      E (F x y * (W o * W t)) ≤ 4 * E (F x y) + 96 * δ + 36 * η := by
    have hs : E (F x y * (W o * W t)) ≤ 2 * E (F x y * W o) + 32 * δ + 12 * η := by
      simpa only [E, F, W, p, δ, conjugationWordMatrix, mul_one, Matrix.sub_mul, Matrix.mul_assoc] using
        hIns [x, y, o] [y, x, o] (by change 6 ≤ 6; decide) t
    linarith only [hs, hCommInsert x y o]
  have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
  have hAXP : E ((X * A - A * X) * P₀) ≤ 208 * δ + 12 * η := by
    have hs := conjugation_right_projection_switch (F .a .controlX) P₀ P₁ hPSum false φ
    change E (F .a .controlX * P₀) ≤ (E (F .a .controlX) + E (F .a .controlX * (P₀-P₁))) / 2 at hs
    rw [hPSub] at hs
    change E ((X * A - A * X) * P₀) ≤ _
    rw [show X * A - A * X = -(F .a .controlX) by change _ = -(A * X - X * A); abel, Matrix.neg_mul, hNeg]
    linarith only [hs, hAX, hCommInsert .a .controlX .controlZ]
  have hBXP : E ((X * B' - B' * X) * P₁) ≤ 208 * δ + 12 * η := by
    have hs := conjugation_right_projection_switch (F .b .controlX) P₀ P₁ hPSum true φ
    change E (F .b .controlX * P₁) ≤ (E (F .b .controlX) + E (F .b .controlX * (P₀-P₁))) / 2 at hs
    rw [hPSub] at hs
    change E ((X * B' - B' * X) * P₁) ≤ _
    rw [show X * B' - B' * X = -(F .b .controlX) by change _ = -(B' * X - X * B'); abel, Matrix.neg_mul, hNeg]
    linarith only [hs, hBX, hCommInsert .b .controlX .controlZ]
  have hExpanded : E (conjugation_expansion_error U C A B' R X P₀ P₁) ≤ 179200 * δ + 43316 * η := by
    have hs := conjugation_expansion_weight_by_clauses U C A B' R X P₀ P₁ (hIso .a) (hIso .b) (hIso .r) (hIso .controlX)
      hP₀ hP₁ hP₀₂ hP₁₂ hPSum φ
    dsimp only at hs
    rw [hPSub] at hs
    change E (conjugation_expansion_error U C A B' R X P₀ P₁) ≤ 14 * (E (prod * C) + E ctrl + E (ctrl * U) +
      2 * E prod + E ((X * A - A * X) * P₀) + E ((X * B' - B' * X) * P₁) + E (X * Z + Z * X) / 2 +
      (E (F .a .controlZ * X) + E (F .r .controlZ * (A * X)) + E (F .b .controlZ * X) +
        E (F .r .controlZ * (B' * X)) + E (F .a .controlZ * (R * X)) + E (F .b .controlZ * (R * X))) / 4) at hs
    linarith only [hs, hProdC, hCtrl, hCtrlU, hProd, hAXP, hBXP, hXZ, hAZ, hBZ, hRZ,
      hCommInsert .a .controlZ .controlX, hCommInsert .b .controlZ .controlX,
      hCommInsert₂ .r .controlZ .a .controlX, hCommInsert₂ .r .controlZ .b .controlX,
      hCommInsert₂ .a .controlZ .r .controlX, hCommInsert₂ .b .controlZ .r .controlX]
  have hSwitched := projectedConjugation_switch_of_score S κ L bits first B prep decode ε η hChsh hScore hComb
    wire hPos q hFit relation a b
  have hProj := conjugation_projected_family_bound U C A B' R X P₀ P₁ φ (128 * δ + 4 * η)
    (179200 * δ + 43316 * η) (128 * δ + 48 * η) hUC hExpanded (hSwitched none .controlX).2
  have hComm₀ : E ((R * P₀ - P₀ * R) * (R * A - B' * R)) ≤ 608 * δ + 52 * η := by
    have hs := conjugation_missing_block_commutation_bound R (R * A) (B' * R) P₀ P₁ hPSum false φ
    dsimp only at hs
    rw [hPSub] at hs
    change E ((R * P₀ - P₀ * R) * (R * A - B' * R)) ≤
      (E (F .r .controlZ * (R * A)) + E (F .r .controlZ * (B' * R))) / 2 at hs
    linarith only [hs, hRZ, hCommInsert₂ .r .controlZ .r .a, hCommInsert₂ .r .controlZ .b .r]
  have hComm₁ : E ((R * P₁ - P₁ * R) * (A * R - R * B')) ≤ 608 * δ + 52 * η := by
    have hs := conjugation_missing_block_commutation_bound R (A * R) (R * B') P₀ P₁ hPSum true φ
    dsimp only at hs
    rw [hPSub] at hs
    change E ((R * P₁ - P₁ * R) * (A * R - R * B')) ≤
      (E (F .r .controlZ * (A * R)) + E (F .r .controlZ * (R * B'))) / 2 at hs
    linarith only [hs, hRZ, hCommInsert₂ .r .controlZ .a .r, hCommInsert₂ .r .controlZ .r .b]
  have hResult := conjugation_relations_from_projected_family A B' R P₀ P₁ (hAdj .r) (hSq .r) hP₀ hP₁ hP₀₂ hP₁₂ hPSum φ
    (4 * (128 * δ + 4 * η) + 4 * (179200 * δ + 43316 * η) + (128 * δ + 48 * η))
    (128 * δ + 48 * η) (128 * δ + 48 * η) (608 * δ + 52 * η) (608 * δ + 52 * η)
    hProj (hSwitched (some false) .r).1 (hSwitched (some true) .r).1 hComm₀ hComm₁
  constructor
  · change E (R * A - B' * R) ≤ _
    have h := hResult.1
    change E (R * A - B' * R) ≤ _ at h
    linarith only [h]
  · change E (A * R - R * B') ≤ _
    have h := hResult.2
    change E (A * R - R * B') ≤ _ at h
    linarith only [h]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMixedParityProducts


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem mixedSmallLarge_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (a b : Qubits 9) :
    let axes := mixedFromBits X Y a
    let U := smallAnswerMatrix B (.small (.small (.parity (.mixed axes, b))))
    sourceQuestionError S κ L first prep q (U - mixedParityMatrix B axes b) ≤ 16 * sourceLocalLoss bits ε η + 4 * η := by
  let axes := mixedFromBits X Y a
  let T := smallLarge (.mixed axes) b
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  have hPos : 0 < B.outW.length := by omega
  let m : List (Fin B.outW.length) := [⟨0, hPos⟩]
  let mask := reportMask (w := B.outW.length) b
  have hLoss (mode : Bool) : bornWeight ψ -
      ((wrapConsistency T mode false).questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hi, ht⟩ := sourceTrial_conjugation_smallLarge_mixed (sampleSourceCoins 0 (fun i => i.elim0)) a b mode
    exact ⟨coins, by rw [hi]; decide, ht⟩
  have hSize : numInstr (B.nativeParityReflection T.first.code m) + numInstr (B.nativeParityReflection T.second.code mask) ≤
      largeParityGateBudget B := by
    have h₁ := smallAnswerWord_numInstr_le B T.first hPos
    have h₂ := mixedParityWord_numInstr_le B axes b
    change numInstr (B.nativeParityReflection T.first.code m) ≤ _ at h₁
    change numInstr (B.nativeParityReflection T.second.code mask) ≤ _ at h₂
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  have h := sourceCrossConsistency_of_hiding S κ L first B prep decode T δ η (largeParityGateBudget B) q hFit
    (Nat.zero_le _) m mask
    (by rw [parityReport_head]; exact firstMarginal_reportBit_check T rfl)
    (fun u v h => by
      rw [parityReport_head, reportMask_parity_eq_dot b v hOut]
      exact smallLarge_report_check (.mixed axes) b u v h)
    (hLoss true) (hLoss false) hSize hHide
  rw [parityReport_head] at h
  exact h

def mixedParityIntersection (a b : Qubits 9) : Qubits 9 := fun i => b i && a i

def mixedParityDifference (a b : Qubits 9) : Qubits 9 := fun i => b i && !a i

/-- Splitting the literal mixed X/Y report on the selected X and Y
coordinates gives the two corresponding pure-basis parity operators. -/
theorem mixedXYParity_product_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hGates : largeParityGateBudget B + 4 * parityFactorBudget B ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (a b : Qubits 9) :
    let axes := mixedFromBits X Y a
    let u := mixedParityDifference a b
    let v := mixedParityIntersection a b
    sourceQuestionError S κ L first prep q (mixedParityMatrix B axes b - pauliBasisMatrix B X u * pauliBasisMatrix B Y v) ≤
      160 * sourceLocalLoss bits ε η + 48 * η := by
  let axes := mixedFromBits X Y a
  let u := mixedParityDifference a b
  let v := mixedParityIntersection a b
  let M := mixedParityMatrix B axes
  let U := pauliBasisMatrix B X u
  let V := pauliBasisMatrix B Y v
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  have hu (i : Fin 9) (hi : u i = true) : axes i = X := by
    change (b i && !a i) = true at hi
    cases ha : a i <;> simp_all [axes, mixedFromBits]
  have hv (i : Fin 9) (hi : v i = true) : axes i = Y := by
    change (b i && a i) = true at hi
    cases ha : a i <;> simp_all [axes, mixedFromBits]
  have hMask : (fun i => xor (u i) (v i)) = b := by
    funext i
    change xor (b i && !a i) (b i && a i) = b i
    cases a i <;> cases b i <;> rfl
  have hLarge : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η := hHide.mono (by omega)
  have hX : E (U - M u) ≤ 16 * δ + 4 * η :=
    mixedParity_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit X axes u hu
  have hY : E (V - M v) ≤ 16 * δ + 4 * η :=
    mixedParity_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit Y axes v hv
  have hInsert : E ((U - M u) * V) ≤ 2 * E (U - M u) + 32 * δ + 12 * η := by
    have hSize : numInstr (pauliBasisWord B X u) + numInstr (mixedParityWord B axes u) +
        2 * numInstr (pauliBasisWord B Y v) ≤ gates := by
      have h₁ : numInstr (pauliBasisWord B X u) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
      have h₂ : numInstr (mixedParityWord B axes u) ≤ parityFactorBudget B := mixedParityWord_numInstr_le _ _ _
      have h₃ : numInstr (pauliBasisWord B Y v) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
      omega
    exact largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit false 1 v
      (pauliBasisWord B X u) (mixedParityWord B axes u) (U - M u)
      (fun z => by rw [pauliBasisWord_run, mixedParityWord_run, Matrix.sub_mulVec]) hSize
  have hIso : (M u)ᴴ * M u = 1 := mixedParityMatrix_isometry _ _ _
  have hMul : M u * M v = M b := (mixedParityMatrix_xor B axes u v).trans (congrArg M hMask)
  have he : M b - U * V = -(((U - M u) * V) + M u * (V - M v)) := by rw [← hMul]; noncomm_ring
  have h : E (((U - M u) * V) + M u * (V - M v)) ≤ 2 * E ((U - M u) * V) + 2 * E (M u * (V - M v)) :=
    sourceQuestionError_add_le S κ L first prep q ((U - M u) * V) (M u * (V - M v))
  have hLeft : E (M u * (V - M v)) = E (V - M v) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
  rw [hLeft] at h
  have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
  change E (M b - U * V) ≤ _
  rw [he, hNeg]
  linarith only [h, hInsert, hX, hY]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeParityAlgebra


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate13_parityProduct_apply (b c : Basis 9) (a d : Qubits 9) (x y : Qubits 9) :
    (parityMatrix b a * parityMatrix c d) x y =
      ∏ i : Fin 9, (parityLocal b a i * parityLocal c d i) (x i) (y i) := by
  rw [Matrix.mul_apply]
  simp only [parityMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  simp only [Matrix.mul_apply, Fintype.prod_sum]

private theorem cvqcPrivate13_axisMatrix_X : axisMatrix X = pauliX := axisMatrix_eq X
private theorem cvqcPrivate13_axisMatrix_Y : axisMatrix Y = pauliY := axisMatrix_eq Y
private theorem cvqcPrivate13_axisMatrix_Z : axisMatrix Z = pauliZ := axisMatrix_eq Z
private theorem cvqcPrivate13_axisMatrix_F : axisMatrix F = sourceAxisF := axisMatrix_eq F
private theorem cvqcPrivate13_axisMatrix_G : axisMatrix G = sourceAxisG := axisMatrix_eq G

private def cvqcPrivate13_groupMatrices (g : Bool) (u : Fin 3) : Matrix Bool Bool ℂ :=
  if g then ![pauliZ, sourceAxisF, sourceAxisG] u else ![pauliX, pauliY, pauliZ] u

private theorem cvqcPrivate13_groupMatrix_eq (g : Bool) (u : Fin 3) : axisMatrix (sourceAxes g u) = cvqcPrivate13_groupMatrices g u := by
  rw [axisMatrix_eq]
  cases g <;> fin_cases u <;> rfl

private theorem cvqcPrivate13_axis_anti_reverse {A B : Matrix Bool Bool ℂ} (h : A * B = -(B * A)) :
    B * A = -(A * B) := by rw [h, neg_neg]

private theorem cvqcPrivate13_localAxis_anti (g : Bool) (u v : Fin 3) (h : u ≠ v) :
    axisMatrix (sourceAxes g u) * axisMatrix (sourceAxes g v) =
      (-1 : ℂ) • (axisMatrix (sourceAxes g v) * axisMatrix (sourceAxes g u)) := by
  simp only [cvqcPrivate13_groupMatrix_eq, neg_one_smul]
  have hXY : pauliX * pauliY = -(pauliY * pauliX) := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, pauliY, Matrix.mul_apply]
  have hXZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, pauliZ, Matrix.mul_apply]
  have hYZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
    ext a b
    cases a <;> cases b <;> simp [pauliY, pauliZ, Matrix.mul_apply]
  have hZF : pauliZ * sourceAxisF = -(sourceAxisF * pauliZ) := by
    ext a b
    cases a <;> cases b <;>
      simp [sourceAxisF, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.real_smul] <;> ring
  have hZG : pauliZ * sourceAxisG = -(sourceAxisG * pauliZ) := by
    ext a b
    cases a <;> cases b <;>
      simp [sourceAxisG, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.real_smul] <;> ring
  have hFG : sourceAxisF * sourceAxisG = -(sourceAxisG * sourceAxisF) := by
    ext a b
    cases a <;> cases b <;>
      simp [sourceAxisF, sourceAxisG, pauliX, pauliY, Matrix.mul_apply, Complex.real_smul] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  cases g <;> fin_cases u <;> fin_cases v <;>
    first
    | contradiction
    | exact hXY
    | exact cvqcPrivate13_axis_anti_reverse hXY
    | exact hXZ
    | exact cvqcPrivate13_axis_anti_reverse hXZ
    | exact hYZ
    | exact cvqcPrivate13_axis_anti_reverse hYZ
    | exact hZF
    | exact cvqcPrivate13_axis_anti_reverse hZF
    | exact hZG
    | exact cvqcPrivate13_axis_anti_reverse hZG
    | exact hFG
    | exact cvqcPrivate13_axis_anti_reverse hFG

/-- The exact swap phase for the two tested sets of three source axes. -/
theorem parityMatrix_group_swap (g : Bool) (u v : Fin 3) (huv : u ≠ v)
    (a d : Qubits 9) :
    let A := parityMatrix (.pure (sourceAxes g u)) a
    let B := parityMatrix (.pure (sourceAxes g v)) d
    A * B = answerSign (dotBits a d) • (B * A) := by
  dsimp only
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, cvqcPrivate13_parityProduct_apply, cvqcPrivate13_parityProduct_apply, dotBits, sign_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h := congrFun (congrFun (cvqcPrivate13_localAxis_anti g u v huv) (x i)) (y i)
  cases ha : a i <;> cases hd : d i <;>
    simp [parityLocal, axes, ha, hd, answerSign, Matrix.smul_apply, smul_eq_mul] at h ⊢ <;>
    exact h

private theorem cvqcPrivate13_xz_axis_product :
    axisMatrix X * axisMatrix Z = (-Complex.I) • axisMatrix Y := by
  rw [cvqcPrivate13_axisMatrix_X, cvqcPrivate13_axisMatrix_Z, cvqcPrivate13_axisMatrix_Y]
  ext a b
  cases a <;> cases b <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]

private theorem cvqcPrivate13_gz_axis_product :
    axisMatrix G * axisMatrix Z = (-Complex.I) • axisMatrix F := by
  rw [cvqcPrivate13_axisMatrix_G, cvqcPrivate13_axisMatrix_Z, cvqcPrivate13_axisMatrix_F]
  ext a b
  cases a <;> cases b <;>
    simp [sourceAxisF, sourceAxisG, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem cvqcPrivate13_uniform_parity_product (w z u : Axis) (c : ℂ)
    (h : axisMatrix w * axisMatrix z = c • axisMatrix u) (mask : Qubits 9) :
    parityMatrix (.pure w) mask * parityMatrix (.pure z) mask =
      (c ^ hammingWeight mask) • parityMatrix (.pure u) mask := by
  ext x y
  rw [cvqcPrivate13_parityProduct_apply]
  have hWeight : (∏ i : Fin 9, if mask i then c else 1) = c ^ hammingWeight mask := by
    rw [← Finset.prod_filter]
    simp only [hammingWeight, Finset.prod_const]
  simp only [Matrix.smul_apply, parityMatrix, Matrix.of_apply, smul_eq_mul, ← hWeight,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases hj : mask j
  · simp [parityLocal, hj]
  · simp only [parityLocal, axes, hj, if_true]
    exact congrFun (congrFun h (x j)) (y j)

private theorem cvqcPrivate13_even_phase (k : ℕ) (hk : Even k) :
    (-Complex.I) ^ k = answerSign ((k / 2) % 2 == 1) := by
  obtain ⟨j, hj⟩ := hk
  have hK : k = 2 * (k / 2) := by omega
  conv_lhs => rw [hK, pow_mul]
  have hi : (-Complex.I) ^ 2 = -1 := by simp [Complex.I_sq]
  rw [hi, pow_eq_pow_mod (k / 2) (by norm_num : (-1 : ℂ) ^ 2 = 1)]
  have hMod : (k / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : (k / 2) % 2 <;> simp [answerSign]

/-- The measured X/Z/Y relation with its exact even-weight sign. -/
theorem parityMatrix_xz_even (mask : Qubits 9) (hm : Even (hammingWeight mask)) :
    parityMatrix (.pure X) mask * parityMatrix (.pure Z) mask =
      answerSign (((hammingWeight mask / 2) % 2) == 1) • parityMatrix (.pure Y) mask := by
  rw [cvqcPrivate13_uniform_parity_product X Z Y (-Complex.I) cvqcPrivate13_xz_axis_product, cvqcPrivate13_even_phase _ hm]

/-- The measured G/Z/F relation with its exact even-weight sign. -/
theorem parityMatrix_gz_even (mask : Qubits 9) (hm : Even (hammingWeight mask)) :
    parityMatrix (.pure G) mask * parityMatrix (.pure Z) mask =
      answerSign (((hammingWeight mask / 2) % 2) == 1) • parityMatrix (.pure F) mask := by
  rw [cvqcPrivate13_uniform_parity_product G Z F (-Complex.I) cvqcPrivate13_gz_axis_product, cvqcPrivate13_even_phase _ hm]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeSmallOperators


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate14_fit : 11 ≤ observableWidth := by decide
private abbrev cvqcPrivate14_activePrefix : Fin 11 ↪ Fin observableWidth := Fin.castLEEmb cvqcPrivate14_fit

abbrev conditionalFlag : Fin 11 := 9
abbrev squareFlag : Fin 11 := 10

private theorem cvqcPrivate14_auxiliarySeed_self {k : ℕ} (ψ : QState k) : auxiliarySeed (Nat.le_refl k) ψ = ψ := by
  funext x
  apply if_pos
  intro j hj
  exact False.elim ((Nat.not_le_of_lt j.isLt) hj)

private theorem cvqcPrivate14_embed_same {n : ℕ} (C : Layered n) :
    Steane.embedCircuit (Fin.castLEEmb (Nat.le_refl n)) C = C := by
  unfold Steane.embedCircuit
  calc
    _ = C.map id := by
      apply List.map_congr_left
      intro l _
      calc
        _ = l.map id := by
          apply List.map_congr_left
          intro i _
          cases i <;> rfl
        _ = l := List.map_id l
    _ = C := List.map_id C

private theorem cvqcPrivate14_liftCircuit_run (C : Layered 11) (ψ : QState 11) :
    runLayered (Steane.embedCircuit cvqcPrivate14_activePrefix C) (auxiliarySeed cvqcPrivate14_fit ψ) =
      auxiliarySeed cvqcPrivate14_fit (nativeSeedMatrix (Nat.le_refl 11) C *ᵥ ψ) := by
  rw [runEmbedded_auxiliarySeed (Nat.le_refl 11) cvqcPrivate14_fit, nativeSeedMatrix_mulVec,
    cvqcPrivate14_auxiliarySeed_self, cvqcPrivate14_embed_same]

private theorem cvqcPrivate14_seed_at_basis {n k : ℕ} (h : k ≤ n) (ψ : QState k) (x : Qubits k) :
    auxiliarySeed h ψ (auxiliaryBasis h x) = ψ x := by
  exact (if_pos (auxiliaryBasis_clean h x)).trans
    (congrArg ψ (funext (Steane.replaceBits_inside (Fin.castLEEmb h) (fun _ => false) x)))

private theorem cvqcPrivate14_observableMatrix_eq_of_basis (q : Observable 9) (M : Matrix (Qubits 11) (Qubits 11) ℂ)
    (h : ∀ (ψ : QState 11) (x : Qubits 11),
      runLayer (observableWord q) (auxiliarySeed cvqcPrivate14_fit ψ) (auxiliaryBasis cvqcPrivate14_fit x) = (M *ᵥ ψ) x) :
    observableMatrix q = M := by
  ext x i
  have hNative := h (Pi.single i 1) x
  change runLayered [observableWord q] (auxiliarySeed cvqcPrivate14_fit (Pi.single i 1)) (auxiliaryBasis cvqcPrivate14_fit x) =
      (M *ᵥ Pi.single i 1) x at hNative
  rw [← nativeSeedMatrix_apply, Matrix.mulVec_single_one] at hNative
  exact hNative

theorem matrix_eq_via_mulVec {A B : Type*} [Fintype B] [DecidableEq B] (M N : Matrix A B ℂ)
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext a i
  have Hv := h (Pi.single i 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at Hv
  exact congrFun Hv a

/-- Exact live single-site Pauli words for either auxiliary half. -/
def sourceAuxX (i : Fin 11) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  nativeSeedMatrix (Nat.le_refl 11) [[.x i]]

def sourceAuxZ (i : Fin 11) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  nativeSeedMatrix (Nat.le_refl 11) [[.s i, .s i]]

theorem sourceAuxX_mulVec (i : Fin 11) (ψ : QState 11) (x : Qubits 11) :
    (sourceAuxX i *ᵥ ψ) x = ψ (Function.update x i (!x i)) := by
  rw [sourceAuxX, nativeSeedMatrix_mulVec, cvqcPrivate14_auxiliarySeed_self]
  exact x_apply_update i ψ x

theorem sourceAuxZ_mulVec (i : Fin 11) (ψ : QState 11) (x : Qubits 11) :
    (sourceAuxZ i *ᵥ ψ) x = answerSign (x i) * ψ x := by
  rw [sourceAuxZ, nativeSeedMatrix_mulVec, cvqcPrivate14_auxiliarySeed_self]
  change (Instr.s i).apply ((Instr.s i).apply ψ) x = _
  rw [nativePhaseGate_run, nativePhaseGate_run]
  cases h : x i <;> simp [answerSign, ← mul_assoc, Complex.I_mul_I]

private theorem cvqcPrivate14_liftAuxX (i : Fin 11) (ψ : QState 11) :
    (Instr.x (cvqcPrivate14_activePrefix i)).apply (auxiliarySeed cvqcPrivate14_fit ψ) = auxiliarySeed cvqcPrivate14_fit (sourceAuxX i *ᵥ ψ) :=
  cvqcPrivate14_liftCircuit_run [[.x i]] ψ

private theorem cvqcPrivate14_liftAuxZ (i : Fin 11) (ψ : QState 11) :
    runLayer [.s (cvqcPrivate14_activePrefix i), .s (cvqcPrivate14_activePrefix i)] (auxiliarySeed cvqcPrivate14_fit ψ) = auxiliarySeed cvqcPrivate14_fit (sourceAuxZ i *ᵥ ψ) :=
  cvqcPrivate14_liftCircuit_run [[.s i, .s i]] ψ

private theorem cvqcPrivate14_parityAction_seed (p : ParityLabel 9) (ψ : QState 11) :
    parityAction p (auxiliarySeed cvqcPrivate14_fit ψ) = auxiliarySeed cvqcPrivate14_fit (parityWithAux p.1 p.2 *ᵥ ψ) := by
  obtain ⟨b, m⟩ := p
  have h := runEmbedded_auxiliarySeed (by decide : 9 ≤ 11) cvqcPrivate14_fit [parityWord (b, m)] ψ
  exact h.trans (congrArg (auxiliarySeed cvqcPrivate14_fit) (parityWithAux_run b m ψ))

theorem observableMatrix_parity (p : ParityLabel 9) :
    observableMatrix (.small (.parity p)) = parityWithAux p.1 p.2 :=
  observableMatrix_eq_of_run _ _ (cvqcPrivate14_parityAction_seed p)

theorem observableMatrix_flagX : observableMatrix (.small .auxiliaryX) = sourceAuxX conditionalFlag :=
  observableMatrix_eq_of_run _ _ (cvqcPrivate14_liftAuxX conditionalFlag)

theorem observableMatrix_flagZ : observableMatrix (.small .auxiliaryZ) = sourceAuxZ conditionalFlag :=
  observableMatrix_eq_of_run _ _ (cvqcPrivate14_liftAuxZ conditionalFlag)

theorem observableMatrix_squareX (a b : Small 9) :
    observableMatrix (.magic a b 0 0) = sourceAuxX squareFlag :=
  observableMatrix_eq_of_run _ _ (cvqcPrivate14_liftAuxX squareFlag)

theorem observableMatrix_squareZ (a b : Small 9) :
    observableMatrix (.magic a b 1 1) = sourceAuxZ squareFlag :=
  observableMatrix_eq_of_run _ _ (cvqcPrivate14_liftAuxZ squareFlag)

theorem observableMatrix_productX (p : ParityLabel 9) :
    observableMatrix (.small (.productX p)) = parityWithAux p.1 p.2 * sourceAuxX conditionalFlag := by
  apply observableMatrix_eq_of_run
  intro ψ
  funext x
  change runLayer (smallWord (.productX p)) (auxiliarySeed cvqcPrivate14_fit ψ) x =
    auxiliarySeed cvqcPrivate14_fit ((parityWithAux p.1 p.2 * sourceAuxX conditionalFlag) *ᵥ ψ) x
  rw [smallProductX_run]
  rw [show (Instr.x conjugationWire).apply (auxiliarySeed cvqcPrivate14_fit ψ) = _ from cvqcPrivate14_liftAuxX conditionalFlag ψ,
    cvqcPrivate14_parityAction_seed, Matrix.mulVec_mulVec]

/-- The preserved flag chooses a diagonal block of the actual reflection. -/
def conditionalParity (a b : ParityLabel 9) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  Matrix.of fun x y => if x conditionalFlag then parityWithAux b.1 b.2 x y else parityWithAux a.1 a.2 x y

theorem observableMatrix_conditional (a b : ParityLabel 9) :
    observableMatrix (.small (.conjugate a b)) = conditionalParity a b := by
  apply cvqcPrivate14_observableMatrix_eq_of_basis
  intro ψ x
  let y := auxiliaryBasis cvqcPrivate14_fit x
  have hScratch : y conjugationScratch = false := auxiliaryBasis_clean cvqcPrivate14_fit x _ (by decide)
  have hFlag : y conjugationWire = x conditionalFlag :=
    Steane.replaceBits_inside cvqcPrivate14_activePrefix (fun _ => false) x conditionalFlag
  change runLayer (smallWord (.conjugate a b)) (auxiliarySeed cvqcPrivate14_fit ψ) y = _
  rw [smallConjugate_run a b _ _ hScratch, cvqcPrivate14_parityAction_seed a, cvqcPrivate14_parityAction_seed b, hFlag]
  change (if x conditionalFlag then auxiliarySeed cvqcPrivate14_fit (parityWithAux b.1 b.2 *ᵥ ψ) (auxiliaryBasis cvqcPrivate14_fit x)
    else auxiliarySeed cvqcPrivate14_fit (parityWithAux a.1 a.2 *ᵥ ψ) (auxiliaryBasis cvqcPrivate14_fit x)) = _
  rw [cvqcPrivate14_seed_at_basis, cvqcPrivate14_seed_at_basis]
  cases hx : x conditionalFlag <;> simp [conditionalParity, Matrix.mulVec, dotProduct, hx]

theorem sourceAuxX_square (i : Fin 11) : sourceAuxX i * sourceAuxX i = 1 := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, sourceAuxX_mulVec, sourceAuxX_mulVec,
    Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]

theorem sourceAuxZ_square (i : Fin 11) : sourceAuxZ i * sourceAuxZ i = 1 := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, sourceAuxZ_mulVec, sourceAuxZ_mulVec]
  cases x i <;> simp [answerSign]

private theorem cvqcPrivate14_unitary_reflection_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : Aᴴ * A = 1) (hS : A * A = 1) : Aᴴ = A := by
  calc
    _ = Aᴴ * (A * A) := by rw [hS, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]

theorem sourceAuxX_hermitian (i : Fin 11) : (sourceAuxX i)ᴴ = sourceAuxX i :=
  cvqcPrivate14_unitary_reflection_hermitian _ (nativeSeedMatrix_isometry _ _) (sourceAuxX_square i)

theorem sourceAuxZ_hermitian (i : Fin 11) : (sourceAuxZ i)ᴴ = sourceAuxZ i :=
  cvqcPrivate14_unitary_reflection_hermitian _ (nativeSeedMatrix_isometry _ _) (sourceAuxZ_square i)

theorem sourceAux_anticommute (i : Fin 11) : sourceAuxX i * sourceAuxZ i = -(sourceAuxZ i * sourceAuxX i) := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxX_mulVec,
    sourceAuxZ_mulVec, sourceAuxZ_mulVec, sourceAuxX_mulVec, Function.update_self]
  cases x i <;> simp [answerSign]

theorem parityWithAux_commutes_Z (p : ParityLabel 9) (i : Fin 11) (hi : 9 ≤ i.val) :
    Commute (parityWithAux p.1 p.2) (sourceAuxZ i) := by
  show parityWithAux p.1 p.2 * sourceAuxZ i = sourceAuxZ i * parityWithAux p.1 p.2
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxZ_mulVec]
  change (∑ y, parityWithAux p.1 p.2 x y * (sourceAuxZ i *ᵥ ψ) y) =
    answerSign (x i) * (∑ y, parityWithAux p.1 p.2 x y * ψ y)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sourceAuxZ_mulVec]
  by_cases h : x i = y i
  · rw [h]
    ring
  · simp only [parityWithAux_aux_ne p.1 p.2 x y i hi h, zero_mul, mul_zero]

theorem parityWithAux_commutes_X (p : ParityLabel 9) (i : Fin 11) (hi : 9 ≤ i.val) :
    Commute (parityWithAux p.1 p.2) (sourceAuxX i) := by
  show parityWithAux p.1 p.2 * sourceAuxX i = sourceAuxX i * parityWithAux p.1 p.2
  let f (x : Qubits 11) := Function.update x i (!x i)
  have hInv (x : Qubits 11) : f (f x) = x := by
    unfold f
    rw [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
  let e : Qubits 11 ≃ Qubits 11 := ⟨f, f, hInv, hInv⟩
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxX_mulVec]
  change (∑ y, parityWithAux p.1 p.2 x y * (sourceAuxX i *ᵥ ψ) y) =
    ∑ y, parityWithAux p.1 p.2 (e x) y * ψ y
  have he (y : Qubits 11) : (sourceAuxX i *ᵥ ψ) y = ψ (e y) := sourceAuxX_mulVec i ψ y
  simp_rw [he]
  change (∑ y, parityWithAux p.1 p.2 x y * ψ (e y)) = ∑ y, parityWithAux p.1 p.2 (e x) y * ψ y
  rw [← e.sum_comp (fun y => parityWithAux p.1 p.2 (e x) y * ψ y)]
  apply Finset.sum_congr rfl
  intro y _
  have hs : parityWithAux p.1 p.2 (e x) (e y) = parityWithAux p.1 p.2 x y :=
    parityWithAux_flip_aux p.1 p.2 x y i hi
  rw [hs]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNOddYSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Flip just the distinguished coordinate in the parity mask. -/
def flipCoordinate {k : ℕ} (a : Qubits k) (j : Fin k) : Qubits k :=
  fun i => xor (a i) (coordinateMask j i)

theorem dotBits_coordinate_left {k : ℕ} (a : Qubits k) (j : Fin k) :
    dotBits (coordinateMask j) a = a j := by
  unfold dotBits
  rw [Finset.sum_eq_single j]
  · simp [coordinateMask]
  · intro i _ hi
    change (coordinateMask j i && a i) = false
    simp [coordinateMask, hi]
  · simp

theorem flipCoordinate_self {k : ℕ} (a : Qubits k) (j : Fin k) :
    flipCoordinate a j j = !(a j) := by
  cases h : a j <;> simp [flipCoordinate, coordinateMask, h]

theorem hammingWeight_flipCoordinate {k : ℕ} (a : Qubits k) (j : Fin k) :
    hammingWeight (flipCoordinate a j) + (a j).toNat =
      hammingWeight a + (!(a j)).toNat := by
  have hSum (u : Qubits k) : hammingWeight u = ∑ i : Fin k, (u i).toNat := by
    calc
      _ = ∑ i : Fin k, if u i = true then (1 : ℕ) else 0 := (Finset.sum_boole _ _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        cases u i <;> rfl
  rw [hSum, hSum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j), flipCoordinate_self]
  have hSame : ∑ i ∈ (Finset.univ : Finset (Fin k)).erase j, (flipCoordinate a j i).toNat =
      ∑ i ∈ (Finset.univ : Finset (Fin k)).erase j, (a i).toNat := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [flipCoordinate, coordinateMask, (Finset.mem_erase.mp hi).1]
  rw [hSame]
  omega

theorem flipCoordinate_even_of_odd {k : ℕ} (a : Qubits k) (j : Fin k)
    (hOdd : dotBits a a = true) :
    dotBits (flipCoordinate a j) (flipCoordinate a j) = false := by
  have h := hammingWeight_flipCoordinate a j
  have ha := dotBits_self_toNat a
  have hb := dotBits_self_toNat (flipCoordinate a j)
  rw [hOdd] at ha
  cases hj : a j <;> cases hb' : dotBits (flipCoordinate a j) (flipCoordinate a j) <;>
    simp only [hj, hb', Bool.toNat_false, Bool.toNat_true, Bool.not_true, Bool.not_false] at * <;> omega

/-- The half-weight sign of an odd mask changes by exactly the signed
Z/X interchange with the fixed anchor coordinate. -/
theorem productSign_flipCoordinate_of_odd (a : Qubits 9) (j : Fin 9) (hOdd : dotBits a a = true) :
    productSign (flipCoordinate a j) =
      xor (productSign a) (dotBits (coordinateMask j) (flipCoordinate a j)) := by
  rw [dotBits_coordinate_left, flipCoordinate_self]
  unfold productSign
  have h := hammingWeight_flipCoordinate a j
  have hh := dotBits_self_toNat a
  rw [hOdd] at hh
  simp only [Bool.toNat_true] at hh
  cases hj : a j
  · simp only [hj, Bool.not_false, Bool.toNat_false, Bool.toNat_true, add_zero] at h
    have hDiv : hammingWeight (flipCoordinate a j) / 2 = hammingWeight a / 2 + 1 := by omega
    rw [hDiv]
    by_cases hp : (hammingWeight a / 2) % 2 = 1
    · have hn : (hammingWeight a / 2 + 1) % 2 = 0 := by omega
      simp [hp, hn]
    · have hn : (hammingWeight a / 2 + 1) % 2 = 1 := by omega
      simp [hp, hn]
  · simp only [hj, Bool.not_true, Bool.toNat_false, Bool.toNat_true, add_zero] at h
    have hDiv : hammingWeight (flipCoordinate a j) / 2 = hammingWeight a / 2 := by omega
    simp [hDiv]

theorem pauliBasisMatrix_anchor_flip {n k : ℕ} (B : RoundStep n) (W : Axis)
    (a : Qubits k) (j : Fin k) :
    pauliBasisMatrix B W (coordinateMask j) * pauliBasisMatrix B W a =
      pauliBasisMatrix B W (flipCoordinate a j) := by
  rw [pauliBasisMatrix_xor]
  congr 1
  funext i
  exact Bool.xor_comm _ _

/-- The exact two-term odd Y telescoping identity on the actual full-report
matrices. Its signed interchange defect has a right-hand Z parity insertion. -/
theorem oddY_normalForm_expansion {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9)
    (hOdd : dotBits a a = true) :
    let e := coordinateMask j
    let b := flipCoordinate a j
    let x := pauliBasisMatrix (k := 9) B X
    let y := pauliBasisMatrix (k := 9) B Y
    let z := pauliBasisMatrix (k := 9) B Z
    let s := answerSign (productSign a)
    let t := answerSign (productSign b)
    let c := answerSign (dotBits e b)
    s • (pauliPhaseOperator B j * x a * z a) - y a =
      y e * (s • ((z e * x b - c • (x b * z e)) * z a) + t • (x b * z b - t • y b)) := by
  dsimp only
  have hs : answerSign (productSign (flipCoordinate a j)) =
      answerSign (productSign a) * answerSign (dotBits (coordinateMask j) (flipCoordinate a j)) := by
    rw [productSign_flipCoordinate_of_odd a j hOdd, answerSign_xor]
  have ht : answerSign (productSign (flipCoordinate a j)) *
      answerSign (productSign (flipCoordinate a j)) = 1 := by
    cases productSign (flipCoordinate a j) <;> simp [answerSign]
  have hy : pauliBasisMatrix B Y a =
      pauliBasisMatrix B Y (coordinateMask j) * pauliBasisMatrix B Y (flipCoordinate a j) := by
    rw [pauliBasisMatrix_anchor_flip]
    congr 1
    funext i
    unfold flipCoordinate
    cases a i <;> cases coordinateMask j i <;> rfl
  conv_lhs => rw [pauliPhaseOperator, hy]
  simp only [Matrix.mul_assoc, pauliBasisMatrix_anchor_flip, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, ← hs, ht, one_smul]
  abel

/-- Right insertion of any tested large parity in a signed comparison of
two products of large parities, using the actual native words. -/
theorem largeParity_product_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (U V : Axis) (a b c : Qubits 9) (sign group : Bool) (i : Fin 3) :
    let W := sourceAxes group i
    let u := pauliBasisMatrix B U a
    let v := pauliBasisMatrix B V b
    let d := u * v - answerSign sign • (v * u)
    let E := sourceQuestionError S κ L first prep q
    E (d * pauliBasisMatrix B W c) ≤ 2 * E d + 32 * sourceLocalLoss bits ε η + 12 * η := by
  let W := sourceAxes group i
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  let u := pauliBasisWord B U a
  let v := pauliBasisWord B V b
  let w := pauliBasisWord B W c
  let p := v ++ u
  let r := u ++ v ++ if sign then nativeNegation wire else []
  let D := pauliBasisMatrix B U a * pauliBasisMatrix B V b -
    answerSign sign • (pauliBasisMatrix B V b * pauliBasisMatrix B U a)
  let Q : Question 9 := .basis (.pure W)
  let T := wrapConsistency (smallLarge (.pure W) c) true true
  have hApp (t₁ t₂ : Layered n) (x : QState n) :
      runLayered (t₁ ++ t₂) x = runLayered t₂ (runLayered t₁ x) :=
    List.foldl_append
  have hDiff (x : QState n) : runLayered p x - runLayered r x = D *ᵥ x := by
    simp only [p, r, D, u, v, hApp, pauliBasisWord_run, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    cases sign
    · simp [answerSign, runLayered]
    · simp [answerSign, nativeNegation_run]
  have hAppN (t₁ t₂ : Layered n) : numInstr (t₁ ++ t₂) = numInstr t₁ + numInstr t₂ := by simp [numInstr]
  have hu : numInstr u ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hv : numInstr v ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hw : numInstr w ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hSize : numInstr p + numInstr r + 2 * numInstr w ≤ phaseGateBudget B := by
    have hn : numInstr (if sign then nativeNegation wire else []) ≤ 6 := by
      cases sign <;> simp [numInstr, nativeNegation]
    simp only [p, r, hAppN, phaseGateBudget]
    omega
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hItem, hTrial⟩ :=
      sourceTrial_smallLarge (sampleSourceCoins 0 (fun j => j.elim0)) group i c true true
    exact ⟨coins, by rw [hItem]; decide, hTrial⟩
  let expected (record : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun j => (decodedLabel S κ L ℓ record (Q.fixedCode ℓ) decode).getD j.val false) c
  have hm := (pureParity_marginal_loss S κ L first B prep decode W c hOut).trans hLoss
  exact sourceQuestionError_native_switching S κ L first B prep p r D hDiff
    q Q hFit (by change 0 ≤ 3; decide) Q.code (reportMask c) (phaseGateBudget B) δ η expected hm hSize hHide

/-- Lemma 4.17 for an odd-weight mask on any framed first question. The
constant is uniform in the mask and in the anchor coordinate. -/
theorem oddY_normalForm_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) (hOdd : dotBits a a = true) :
    sourceQuestionError S κ L first prep q
      (answerSign (productSign a) • (pauliPhaseOperator B j * pauliBasisMatrix B X a * pauliBasisMatrix B Z a)
        - pauliBasisMatrix B Y a) ≤ 169888 * sourceLocalLoss bits ε η + 23712 * η := by
  let e := coordinateMask j
  let b := flipCoordinate a j
  let x := pauliBasisMatrix (k := 9) B X
  let y := pauliBasisMatrix (k := 9) B Y
  let z := pauliBasisMatrix (k := 9) B Z
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let D := z e * x b - answerSign (dotBits e b) • (x b * z e)
  let V := x b * z b - answerSign (productSign b) • y b
  have hBudget : largeParityGateBudget B ≤ phaseGateBudget B := by
    unfold largeParityGateBudget magicSquareGateBudget phaseGateBudget
    omega
  have hD : E D ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono hBudget) wire hOut q hFit false 2 0 (by decide) e b
  have hV : E V ≤ 48 * δ + 4 * η :=
    evenProduct_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono hBudget) wire hOut q hFit false b (flipCoordinate_even_of_odd a j hOdd)
  have hIns : E (D * z a) ≤ 2 * E D + 32 * δ + 12 * η :=
    largeParity_product_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      hHide wire hOut q hFit Z X e b a (dotBits e b) false 2
  have hAdd := sourceQuestionError_add_le S κ L first prep q
    (answerSign (productSign a) • (D * z a)) (answerSign (productSign b) • V)
  dsimp only at hAdd
  rw [sourceQuestionError_sign, sourceQuestionError_sign] at hAdd
  rw [oddY_normalForm_expansion B j a hOdd,
    sourceQuestionError_left_iso S κ L first prep q _ _ (pauliBasisMatrix_isometry B Y e)]
  change E (answerSign (productSign a) • (D * z a) + answerSign (productSign b) • V) ≤ _
  change E (answerSign (productSign a) • (D * z a) + answerSign (productSign b) • V) ≤
    2 * E (D * z a) + 2 * E V at hAdd
  linarith

/-- The normal form of the product of the Y generators on the selected
coordinates is `ω^|a| X(a) Z(a)`. -/
def _root_.QSampVerif.ExtendedPauli.yWord {k : ℕ} (a : Qubits k) : ExtendedPauli k :=
  ⟨(hammingWeight a : ZMod 4), fun i => ⟨a i, false, a i⟩⟩

theorem weight_phase_bits (a : Qubits 9) :
    ((hammingWeight a : ZMod 4).val.testBit 0 = dotBits a a) ∧
    ((hammingWeight a : ZMod 4).val.testBit 1 = productSign a) := by
  have h (i : ℕ) (hi : i < 2) :
      (hammingWeight a : ZMod 4).val.testBit i = (hammingWeight a).testBit i := by
    rw [ZMod.val_natCast]
    change (hammingWeight a % 2 ^ 2).testBit i = (hammingWeight a).testBit i
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  rw [h 0 (by decide), h 1 (by decide), Nat.testBit_zero]
  constructor
  · have hd := dotBits_self_toNat a
    cases ha : dotBits a a <;> simp [ha] at hd ⊢
    · omega
    · omega
  · simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, productSign]
    cases h : (hammingWeight a / 2) % 2 == 1 <;> simp_all

theorem compiledPauliMatrix_yWord {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :
    compiledPauliMatrix B j (ExtendedPauli.yWord a) =
      answerSign (productSign a) • ((if dotBits a a then pauliPhaseOperator B j else 1) *
        pauliBasisMatrix B X a * pauliBasisMatrix B Z a) := by
  obtain ⟨hLow, hHigh⟩ := weight_phase_bits a
  simp only [compiledPauliMatrix, pauliPhasePower, pauliNormalMatrix, ExtendedPauli.yWord, hLow, hHigh,
    pauliBasisMatrix_zero, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc]

/-- Lemma 4.17 for every individual mask, including the literal even-product
case. The bound is independent of the framed first question. -/
theorem compiledPauliMatrix_yWord_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j (ExtendedPauli.yWord a) - pauliBasisMatrix B Y a) ≤
      169888 * sourceLocalLoss bits ε η + 23712 * η := by
  rw [compiledPauliMatrix_yWord]
  cases h : dotBits a a
  · let D := pauliBasisMatrix B X a * pauliBasisMatrix B Z a - answerSign (productSign a) • pauliBasisMatrix B Y a
    have hBudget : largeParityGateBudget B ≤ phaseGateBudget B := by
      unfold largeParityGateBudget magicSquareGateBudget phaseGateBudget
      omega
    have hD : sourceQuestionError S κ L first prep q D ≤ 48 * sourceLocalLoss bits ε η + 4 * η :=
      evenProduct_error_of_score S κ L bits first B prep decode ε η hChsh hScore
        (hHide.mono hBudget) wire hOut q hFit false a h
    have hEq : answerSign (productSign a) • (pauliBasisMatrix B X a * pauliBasisMatrix B Z a) -
        pauliBasisMatrix B Y a = answerSign (productSign a) • D := by
      dsimp only [D]
      rw [smul_sub, smul_smul]
      cases productSign a <;> simp [answerSign]
    simp only [Bool.false_eq_true, if_false, Matrix.one_mul, hEq, sourceQuestionError_sign]
    have hδ : 0 ≤ sourceLocalLoss bits ε η := by unfold sourceLocalLoss; positivity
    linarith
  · simpa only [h, if_true] using
      oddY_normalForm_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore hHide wire hOut q hFit j a h

/-- The Y normal form estimate averaged over an arbitrary distribution on
masks, with the same uniform constants as the pointwise version. -/
theorem compiledPauliMatrix_yWord_average_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (μ : Qubits 9 → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) :
    (∑ a, μ a * sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j (ExtendedPauli.yWord a) - pauliBasisMatrix B Y a)) ≤
      169888 * sourceLocalLoss bits ε η + 23712 * η := by
  calc
    _ ≤ ∑ a, μ a * (169888 * sourceLocalLoss bits ε η + 23712 * η) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (compiledPauliMatrix_yWord_error_of_score
        S κ L bits first B prep decode ε η hε hη hChsh hScore hHide wire hOut q hFit j a) (hμ a)
    _ = _ := by rw [← Finset.sum_mul, hNorm, one_mul]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNOrderedParityReadouts


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

abbrev ParityJob := Fin 9 × ParityLabel 9

private abbrev cvqcPrivate16_dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit
private abbrev cvqcPrivate16_smallPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)
private abbrev cvqcPrivate16_bodyPrefix : Fin 9 ↪ Fin secondBodyWidth := Fin.castLEEmb (by decide)
private abbrev cvqcPrivate16_writeBank := secondLayout.report

private def cvqcPrivate16_operation (p : ParityJob) : Layered secondBodyWidth :=
  wordMeasurement (secondLayout.slot p.1) (observableWord (parityLabel p.2.1 p.2.2))

/-- Apply the chosen native parity probes in chronological order. -/
def parityReadouts (jobs : List ParityJob) : Layered secondBodyWidth :=
  jobs.flatMap cvqcPrivate16_operation

def parityReadoutWires (jobs : List ParityJob) : List (Fin secondBodyWidth) :=
  jobs.map fun p => cvqcPrivate16_writeBank p.1

def parityReadoutClean (jobs : List ParityJob) (x : Qubits secondBodyWidth) : Prop :=
  ∀ j : Fin secondBodyWidth, 11 ≤ j.val → j ∉ parityReadoutWires jobs → x j = false

/-- The recorded data projection is the ordered product corresponding to
the native instructions and their actual outcome bits. -/
def parityReadoutProduct (jobs : List ParityJob) (x : Qubits secondBodyWidth) :
    Matrix (Qubits 11) (Qubits 11) ℂ :=
  jobs.foldl (fun M p => parityProjector p.2.1 p.2.2 (x (cvqcPrivate16_writeBank p.1)) * M) 1

private theorem cvqcPrivate16_readoutProduct_same {jobs : List ParityJob} (x y : Qubits secondBodyWidth)
    (h : ∀ j ∈ parityReadoutWires jobs, x j = y j) :
    parityReadoutProduct jobs x = parityReadoutProduct jobs y := by
  unfold parityReadoutProduct
  let R (z : Qubits secondBodyWidth) (M : Matrix (Qubits 11) (Qubits 11) ℂ) (p : ParityJob) :=
    parityProjector p.2.1 p.2.2 (z (cvqcPrivate16_writeBank p.1)) * M
  have hFold (M : Matrix (Qubits 11) (Qubits 11) ℂ) : jobs.foldl (R x) M = jobs.foldl (R y) M := by
    induction jobs generalizing M with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldl_cons]
      have hP : R x M p = R y M p := by
        unfold R
        rw [h _ (List.mem_cons_self)]
      rw [hP]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
  exact hFold 1

private theorem cvqcPrivate16_placed_parity_job (p : ParityJob) :
    [(observableWord (parityLabel p.2.1 p.2.2)).map (Steane.embedInstr ((secondLayout.slot p.1).data))] =
      Steane.embedCircuit cvqcPrivate16_bodyPrefix [parityWord p.2] := by
  unfold Steane.embedCircuit
  change [(List.map (Steane.embedInstr sourceData) (parityWord p.2)).map (Steane.embedInstr secondLayout.data)] =
    [(parityWord p.2).map (Steane.embedInstr cvqcPrivate16_bodyPrefix)]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

private theorem cvqcPrivate16_replace_bank_work (x : Qubits secondBodyWidth) (u : Qubits 9)
    (j : Fin secondBodyWidth) (hj : 11 ≤ j.val) : Steane.replaceBits cvqcPrivate16_bodyPrefix x u j = x j := by
  apply Steane.replaceBits_outside
  rintro ⟨i, he⟩
  have hval := congrArg Fin.val he
  change i.val = j.val at hval
  have hi := i.isLt
  omega

/-- Distinct target report slots give exactly the ordered product of the
data projectors, with the original zero-workspace constraints. -/
theorem parityReadouts_run (jobs : List ParityJob) (hn : (parityReadoutWires jobs).Nodup)
    (ψ : QState 11) (x : Qubits secondBodyWidth) :
    runLayered (parityReadouts jobs) (auxiliarySeed basisBodyFit ψ) x =
      if parityReadoutClean jobs x then (parityReadoutProduct jobs x *ᵥ ψ) (x ∘ cvqcPrivate16_dataPrefix) else 0 := by
  induction jobs using List.reverseRecOn generalizing x with
  | nil =>
    have h : parityReadoutClean [] x ↔ ∀ j : Fin secondBodyWidth, 11 ≤ j.val → x j = false := by
      simp [parityReadoutClean, parityReadoutWires]
    change auxiliarySeed basisBodyFit ψ x = if parityReadoutClean [] x then (1 *ᵥ ψ) (x ∘ cvqcPrivate16_dataPrefix) else 0
    rw [Matrix.one_mulVec]
    exact if_congr h.symm rfl rfl
  | append_singleton jobs p ih =>
    let L := secondLayout.slot p.1
    let w := observableWord (parityLabel p.2.1 p.2.2)
    let read := cvqcPrivate16_writeBank p.1
    let y := Function.update x read false
    let φ := runLayered (parityReadouts jobs) (auxiliarySeed basisBodyFit ψ)
    have hWritten : parityReadoutWires (jobs ++ [p]) = parityReadoutWires jobs ++ [read] := by simp [parityReadoutWires, read]
    rw [hWritten] at hn
    have hOld := (List.nodup_append.mp hn).1
    have hNot : read ∉ parityReadoutWires jobs :=
      fun hm => (List.nodup_append.mp hn).2.2 read hm read (by simp) rfl
    have hRead : 11 ≤ read.val := by change 11 ≤ 12 + p.1.val; omega
    have hWrittenHigh (j : Fin secondBodyWidth) (hj : j ∈ parityReadoutWires jobs) : 11 ≤ j.val := by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hj
      change 11 ≤ 12 + q.1.val
      omega
    have hScratch : 11 ≤ L.scratch.val := by change 11 ≤ 21; decide
    have hScratchOff : L.scratch ∉ parityReadoutWires jobs := by
      rintro h
      obtain ⟨q, _, hq⟩ := List.mem_map.mp h
      exact secondLayout.scratchOffReport q.1 hq.symm
    have hCtrlZero (z : Qubits secondBodyWidth) (hz : z L.control = true) : φ z = 0 := by
      rw [show φ z = _ from ih hOld z, if_neg]
      intro h
      exact Bool.noConfusion ((h read hRead hNot).symm.trans hz)
    have hScratchZero (z : Qubits secondBodyWidth) (hz : z L.scratch = true) : φ z = 0 := by
      rw [show φ z = _ from ih hOld z, if_neg]
      intro h
      exact Bool.noConfusion ((h L.scratch hScratch hScratchOff).symm.trans hz)
    have hSupport : parityReadoutClean jobs y ↔ parityReadoutClean (jobs ++ [p]) x := by
      constructor
      · intro h j hj hOff
        rw [hWritten, List.mem_append, List.mem_singleton, not_or] at hOff
        exact (Function.update_of_ne hOff.2 false x).symm.trans (h j hj hOff.1)
      · intro h j hj hOff
        by_cases hAt : j = read
        · subst j
          exact Function.update_self ..
        · change Function.update x read false j = false
          rw [Function.update_of_ne hAt]
          apply h j hj
          rw [hWritten, List.mem_append, List.mem_singleton, not_or]
          exact ⟨hOff, hAt⟩
    have hPrefix : y ∘ cvqcPrivate16_dataPrefix = x ∘ cvqcPrivate16_dataPrefix := by
      funext j
      apply Function.update_of_ne
      intro h
      have he := congrArg Fin.val h
      change j.val = read.val at he
      have hJ := j.isLt
      omega
    have hPrev : parityReadoutProduct jobs y = parityReadoutProduct jobs x := by
      apply cvqcPrivate16_readoutProduct_same y x
      intro j hj
      apply Function.update_of_ne
      rintro rfl
      exact hNot hj
    have hCircuit : parityReadouts (jobs ++ [p]) = parityReadouts jobs ++ wordMeasurement L w := by
      simp [parityReadouts, cvqcPrivate16_operation, L, w]
    have hAppend (a b : Layered secondBodyWidth) (χ : QState secondBodyWidth) :
        runLayered (a ++ b) χ = runLayered b (runLayered a χ) := List.foldl_append ..
    rw [hCircuit, hAppend]
    change runLayered (wordMeasurement L w) φ x = _
    have hProduct : parityReadoutProduct (jobs ++ [p]) x =
        parityProjector p.2.1 p.2.2 (x read) * parityReadoutProduct jobs x := by
      simp only [parityReadoutProduct, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    by_cases hs : x L.scratch = true
    · rw [wordMeasurement_clean L w φ hScratchZero x hs]
      have hOff : L.scratch ∉ parityReadoutWires (jobs ++ [p]) := by
        rw [hWritten, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hScratchOff, secondLayout.scratchOffReport p.1⟩
      have hFalse : ¬parityReadoutClean (jobs ++ [p]) x := by
        intro h
        exact Bool.noConfusion ((h L.scratch hScratch hOff).symm.trans hs)
      rw [if_neg hFalse]
    · have hs₀ := Bool.eq_false_of_not_eq_true hs
      have hProbe := wordMeasurement_run L w φ hCtrlZero x hs₀
      dsimp only at hProbe
      rw [hProbe, ← embedRun_update L.data w L.control L.controlOffData φ x false]
      have hAct : runLayer (w.map (Steane.embedInstr L.data)) φ y =
          if parityReadoutClean jobs y then
            (parityWithAux p.2.1 p.2.2 *ᵥ (parityReadoutProduct jobs y *ᵥ ψ)) (y ∘ cvqcPrivate16_dataPrefix)
          else 0 := by
        change runLayered [w.map (Steane.embedInstr L.data)] φ y = _
        rw [cvqcPrivate16_placed_parity_job, Steane.runEmbedded_apply]
        let ok := parityReadoutClean jobs y
        have hKeep (u : Qubits 9) : parityReadoutClean jobs (Steane.replaceBits cvqcPrivate16_bodyPrefix y u) ↔ ok :=
          ⟨fun h j hj hm => (cvqcPrivate16_replace_bank_work y u j hj).symm.trans (h j hj hm),
            fun h j hj hm => (cvqcPrivate16_replace_bank_work y u j hj).trans (h j hj hm)⟩
        by_cases hClean : ok
        · rw [if_pos hClean]
          have hF (u : Qubits 9) :
              φ (Steane.replaceBits cvqcPrivate16_bodyPrefix y u) = (parityReadoutProduct jobs y *ᵥ ψ)
                (Steane.replaceBits cvqcPrivate16_smallPrefix (y ∘ cvqcPrivate16_dataPrefix) u) := by
            rw [show φ (Steane.replaceBits cvqcPrivate16_bodyPrefix y u) = _ from ih hOld _,
              if_pos ((hKeep u).mpr hClean)]
            have hProd := cvqcPrivate16_readoutProduct_same (Steane.replaceBits cvqcPrivate16_bodyPrefix y u) y
              (fun j hj => cvqcPrivate16_replace_bank_work y u j (hWrittenHigh j hj))
            rw [hProd]
            exact congrArg ((parityReadoutProduct jobs y) *ᵥ ψ)
              (replacePrefix (by decide : 9 ≤ 11) basisBodyFit y u)
          simp_rw [hF]
          have hNative := congrFun (parityWithAux_run p.2.1 p.2.2 (parityReadoutProduct jobs y *ᵥ ψ))
            (y ∘ cvqcPrivate16_dataPrefix)
          rw [Steane.runEmbedded_apply] at hNative
          exact hNative
        · rw [if_neg hClean]
          have hF (u : Qubits 9) : φ (Steane.replaceBits cvqcPrivate16_bodyPrefix y u) = 0 := by
            rw [show φ (Steane.replaceBits cvqcPrivate16_bodyPrefix y u) = _ from ih hOld _,
              if_neg (fun h => hClean ((hKeep u).mp h))]
          simp_rw [hF]
          rw [Steane.runLayered_zero]
      change (φ y + answerSign (x read) * runLayer (w.map (Steane.embedInstr L.data)) φ y) / 2 = _
      rw [hAct, show φ y = _ from ih hOld y, hProduct]
      by_cases hClean : parityReadoutClean jobs y
      · simp only [if_pos hClean, if_pos (hSupport.mp hClean)]
        rw [hPrev, hPrefix]
        rw [Matrix.mulVec_mulVec, parityProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
          Matrix.smul_mul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [if_neg hClean, if_neg (fun h => hClean (hSupport.mpr h)), mul_zero, add_zero, zero_div]

/-- The literal joint question uses the two ordered physical probes. -/
theorem jointParity_readouts (p q : ParityLabel 9)
    (h : (Question.joint [parityLabel p.1 p.2, parityLabel q.1 q.2]).answerBits ≤ 9) :
    questionCircuit secondLayout (.joint [parityLabel p.1 p.2, parityLabel q.1 q.2]) h =
      parityReadouts [(0, p), (1, q)] := by
  simp [questionCircuit, jointCircuit, parityReadouts, cvqcPrivate16_operation, List.finRange_succ, List.finRange_zero]
  rfl

theorem jointParity_wires (p q : ParityLabel 9) : (parityReadoutWires [(0, p), (1, q)]).Nodup := by
  change [secondLayout.report 0, secondLayout.report 1].Nodup
  decide

theorem jointParity_matrix (p q : ParityLabel 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (parityReadouts [(0, p), (1, q)]) x i =
      if parityReadoutClean [(0, p), (1, q)] x then
        (parityProjector q.1 q.2 (x (secondLayout.report 1)) *
          parityProjector p.1 p.2 (x (secondLayout.report 0))) (x ∘ cvqcPrivate16_dataPrefix) i else 0 := by
  rw [nativeSeedMatrix_apply, parityReadouts_run _ (jointParity_wires p q)]
  simp only [parityReadoutProduct, List.foldl_cons, List.foldl_nil, Matrix.mul_one, Matrix.mulVec_single_one]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPauliGMultiplication


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem overlapCentralPhase {k : ℕ} (a b : Qubits k) :
    (∑ i, ((2 * (a i && b i).toNat : ℕ) : ZMod 4)) =
      ((2 * (dotBits a b).toNat : ℕ) : ZMod 4) := by
  rw [← Nat.cast_sum, ← Finset.mul_sum]
  apply ZMod.val_injective
  simp only [ZMod.val_natCast]
  have h : (dotBits a b).toNat = (∑ i, (a i && b i).toNat) % 2 :=
    sumBool_toNat_modTwo Finset.univ (fun i => a i && b i)
  rw [h]
  omega

theorem pauliPhasePower_add_even {n k : ℕ} (B : RoundStep n) (j : Fin k) (p : ZMod 4) (b : Bool) :
    pauliPhasePower B j (p + if b then 2 else 0) = answerSign b • pauliPhasePower B j p := by
  cases b
  · simp [answerSign]
  · obtain ⟨hs, hr⟩ := phaseBits_add_two p
    have hSign (t : Bool) : answerSign (!t) = -answerSign t := by
      cases t <;> simp [answerSign]
    simp only [if_true, pauliPhasePower, hs, hr, hSign, neg_smul, show answerSign true = -1 from rfl, one_smul]

theorem compiledPauliMatrix_gWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (a : Qubits k) :
    compiledPauliMatrix B j (ExtendedPauli.gWord a) = pauliBasisMatrix B G a := by
  simp [compiledPauliMatrix, pauliNormalMatrix, ExtendedPauli.gWord, pauliPhasePower_zero, pauliBasisMatrix_zero]

/-- The G-generator multiplication error is exactly one Z/G interchange
preceded by an isometric physical prefix. -/
theorem compiledPauliMatrix_mul_gWord_defect {n k : ℕ} (B : RoundStep n) (j : Fin k)
    (g : ExtendedPauli k) (a : Qubits k) :
    let u := fun i => (g.word i).x
    let v := fun i => (g.word i).g
    let z := fun i => (g.word i).z
    let px := pauliPhasePower B j g.phase * pauliBasisMatrix B X u * pauliBasisMatrix B G v
    let Zg := pauliBasisMatrix B Z z
    let Ga := pauliBasisMatrix B G a
    compiledPauliMatrix B j g * compiledPauliMatrix B j (ExtendedPauli.gWord a) -
        compiledPauliMatrix B j (g * ExtendedPauli.gWord a) =
      px * (Zg * Ga - answerSign (dotBits z a) • (Ga * Zg)) := by
  let u := fun i => (g.word i).x
  let v := fun i => (g.word i).g
  let z := fun i => (g.word i).z
  let P := pauliPhasePower B j g.phase
  let Xg := pauliBasisMatrix B X u
  let Gg := pauliBasisMatrix B G v
  let Zg := pauliBasisMatrix B Z z
  let Ga := pauliBasisMatrix B G a
  let p := dotBits z a
  have hPhase : (g * ExtendedPauli.gWord a).phase = g.phase + (if p then 2 else 0) := by
    rw [ExtendedPauli.mul_phase]
    have hTwist (i : Fin k) :
        ExtendedPauliLetter.phaseTwist (g.word i) ((ExtendedPauli.gWord a).word i) =
          ((2 * (z i && a i).toNat : ℕ) : ZMod 4) := by
      simp [ExtendedPauli.gWord, ExtendedPauliLetter.phaseTwist, z]
    simp_rw [hTwist]
    rw [overlapCentralPhase]
    rw [show (ExtendedPauli.gWord a).phase = 0 from rfl, add_zero]
    change g.phase + ((2 * p.toNat : ℕ) : ZMod 4) = _
    cases p <;> rfl
  have hX : (fun i => ((g * ExtendedPauli.gWord a).word i).x) = u := by
    funext i
    simp [u, ExtendedPauli.gWord, ExtendedPauliLetter.product]
  have hG : (fun i => ((g * ExtendedPauli.gWord a).word i).g) = fun i => xor (v i) (a i) := by
    funext i
    rfl
  have hZ : (fun i => ((g * ExtendedPauli.gWord a).word i).z) = z := by
    funext i
    simp [z, ExtendedPauli.gWord, ExtendedPauliLetter.product]
  have hNormal : compiledPauliMatrix B j (g * ExtendedPauli.gWord a) =
      (P * Xg * Gg) * (answerSign p • (Ga * Zg)) := by
    simp only [compiledPauliMatrix, pauliNormalMatrix, hPhase, hX, hG, hZ, pauliPhasePower_add_even,
      ← pauliBasisMatrix_xor, P, Xg, Gg, Ga, Zg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [compiledPauliMatrix_gWord, hNormal]
  change (P * (Xg * Gg * Zg)) * Ga - (P * Xg * Gg) * (answerSign p • (Ga * Zg)) =
    (P * Xg * Gg) * (Zg * Ga - answerSign p • (Ga * Zg))
  simp only [Matrix.mul_sub, Matrix.mul_assoc]

/-- HN's tested full Z/G relation closes the G-generator case of the
right-multiplication estimate for the actual randomized representation. -/
theorem compiledPauliMatrix_mul_gWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j g * compiledPauliMatrix B j (ExtendedPauli.gWord a) -
        compiledPauliMatrix B j (g * ExtendedPauli.gWord a)) ≤ 42432 * sourceLocalLoss bits ε η + 5920 * η := by
  let u := fun i => (g.word i).x
  let v := fun i => (g.word i).g
  let z := fun i => (g.word i).z
  let W := pauliBasisMatrix B Z z * pauliBasisMatrix B G a -
    answerSign (dotBits z a) • (pauliBasisMatrix B G a * pauliBasisMatrix B Z z)
  have hW := largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore hHide
    wire hOut q hFit true 0 2 (by decide) z a
  change sourceQuestionError S κ L first prep q W ≤ _ at hW
  rw [compiledPauliMatrix_mul_gWord_defect]
  have hIsoX := pauliBasisMatrix_isometry B X u
  have hIsoG := pauliBasisMatrix_isometry B G v
  have hIsoP := pauliPhasePower_isometry B j g.phase
  have hSame : sourceQuestionError S κ L first prep q
      (pauliPhasePower B j g.phase * pauliBasisMatrix B X u * pauliBasisMatrix B G v * W) =
      sourceQuestionError S κ L first prep q W := by
    simp only [sourceQuestionError, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      bornWeight_isometry _ hIsoP, bornWeight_isometry _ hIsoX, bornWeight_isometry _ hIsoG]
  exact (le_of_eq hSame).trans hW

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPhaseCommutation


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private def cvqcPrivate18_phaseCommuteSign (a b : Qubits 9) (position pos : Fin 3) : Bool :=
  if position = pos then false else dotBits b a

/-- Move a full-report observable through its own three-axis phase. The
matching axis commutes exactly and the two other signs cancel. -/
theorem phaseTriple_commutation_expansion {n : ℕ} (B : RoundStep n) (group : Bool)
    (a b : Qubits 9) (pos : Fin 3) :
    let U := fun i => pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group i)) a
    let W := pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group pos)) b
    let p := cvqcPrivate18_phaseCommuteSign a b
    let D := fun i => W * U i - answerSign (p i pos) • (U i * W)
    W * phaseTripleMatrix B group a - phaseTripleMatrix B group a * W =
      D 0 * U 1 * U 2 + answerSign (p 0 pos) • (U 0 * (D 1 * U 2)) +
        answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2)) := by
  let U := fun i => pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group i)) a
  let W := pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group pos)) b
  let p := cvqcPrivate18_phaseCommuteSign a b
  let D := fun i => W * U i - answerSign (p i pos) • (U i * W)
  have hSign : (answerSign (p 0 pos) * answerSign (p 1 pos)) * answerSign (p 2 pos) = 1 := by
    fin_cases pos <;> cases h : dotBits b a <;> simp [p, cvqcPrivate18_phaseCommuteSign, answerSign, h]
  change W * (U 0 * U 1 * U 2) - U 0 * U 1 * U 2 * W =
    D 0 * U 1 * U 2 + answerSign (p 0 pos) • (U 0 * (D 1 * U 2)) +
      answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2))
  simp only [D, answerSign_xor, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_smul, Matrix.mul_assoc, hSign, one_smul]
  abel

/-- Each physical phase centralizes every parity from its own source
triple with two explicit right insertions of tested native reflection words. -/
theorem phaseTriple_commutation_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (a b : Qubits 9) (pos : Fin 3) :
    let W := pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group pos)) b
    sourceQuestionError S κ L first prep q
      (W * phaseTripleMatrix B group a - phaseTripleMatrix B group a * W) ≤
      1188608 * sourceLocalLoss bits ε η + 165952 * η := by
  let idx := phaseAxisIndex group
  let axis := fun i => sourceAxes group (idx i)
  let U := fun i => pauliBasisMatrix B (axis i) a
  let W := pauliBasisMatrix B (axis pos) b
  let p := cvqcPrivate18_phaseCommuteSign a b
  let D := fun i => W * U i - answerSign (p i pos) • (U i * W)
  let δ := sourceLocalLoss bits ε η
  let E := sourceQuestionError S κ L first prep q
  let C := 42432 * δ + 5920 * η
  have hLocal (i : Fin 3) : E (D i) ≤ C := by
    by_cases h : i = pos
    · subst i
      have hComm : W * U pos = U pos * W := by
        dsimp only [W, U]
        rw [pauliBasisMatrix_xor, pauliBasisMatrix_xor]
        exact congrArg (pauliBasisMatrix B (axis pos)) (funext fun j => Bool.xor_comm _ _)
      have hZero : D pos = 0 := by simp [D, p, cvqcPrivate18_phaseCommuteSign, answerSign, hComm]
      rw [hZero]
      have hEZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
      rw [hEZero]
      have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
      positivity
    · have hne : idx i ≠ idx pos := fun he => h (phaseAxisIndex_injective group he)
      have hs : p i pos = dotBits b a := if_neg h
      simpa only [D, hs, W, U, axis, E, C, δ] using
        largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
          (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit group
          (idx pos) (idx i) hne b a
  have hInsert (i j k : Fin 3) :
      E (D i * U j) ≤ 2 * E (D i) + 32 * δ + 12 * η ∧
        E (D i * U j * U k) ≤ 4 * E (D i) + 96 * δ + 36 * η := by
    have h := largeParity_products_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (phaseTransferGateBudget B) hHide wire hOut q hFit [(axis pos, b), (axis i, a)] [(axis i, a), (axis pos, b)]
      (p i pos) group group (idx j) (idx k) a a (by
        change 8 * parityFactorBudget B + 6 ≤ 10 * parityFactorBudget B + 6
        omega)
    simpa only [largeParityProduct, Matrix.mul_one, D, W, U, axis, E, δ] using h
  let e₀ := D 0 * U 1 * U 2
  let e₁ := answerSign (p 0 pos) • (U 0 * (D 1 * U 2))
  let e₂ := answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2))
  have h₀ : E e₀ ≤ 4 * C + 96 * δ + 36 * η := by
    have h := (hInsert 0 1 2).2
    linarith [hLocal 0]
  have iso (i : Fin 3) : (U i)ᴴ * U i = 1 := pauliBasisMatrix_isometry _ _ _
  have h₁ : E e₁ ≤ 2 * C + 32 * δ + 12 * η := by
    change E (answerSign (p 0 pos) • (U 0 * (D 1 * U 2))) ≤ _
    rw [show E (answerSign (p 0 pos) • (U 0 * (D 1 * U 2))) = E (U 0 * (D 1 * U 2)) from
      sourceQuestionError_sign S κ L first prep q _ _, show E (U 0 * (D 1 * U 2)) = E (D 1 * U 2) from
      sourceQuestionError_left_iso S κ L first prep q _ _ (iso 0)]
    linarith [(hInsert 1 2 2).1, hLocal 1]
  have h₂ : E e₂ ≤ C := by
    change E (answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2))) ≤ _
    rw [show E (answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2))) = E (U 0 * (U 1 * D 2)) from
      sourceQuestionError_sign S κ L first prep q _ _, show E (U 0 * (U 1 * D 2)) = E (U 1 * D 2) from
      sourceQuestionError_left_iso S κ L first prep q _ _ (iso 0), show E (U 1 * D 2) = E (D 2) from
      sourceQuestionError_left_iso S κ L first prep q _ _ (iso 1)]
    exact hLocal 2
  have hSum : E (e₀ + e₁ + e₂) ≤ 4 * (E e₀ + E e₁ + E e₂) :=
    sourceQuestionError_add_three_le S κ L first prep q _ _ _
  change E (W * phaseTripleMatrix B group a - phaseTripleMatrix B group a * W) ≤ 1188608 * δ + 165952 * η
  rw [phaseTriple_commutation_expansion B group a b pos]
  change E (e₀ + e₁ + e₂) ≤ _
  dsimp only [C] at h₀ h₁ h₂
  linarith

/-- The original phase centralizes the other source triple after transferring
to its matching alternate phase and switching back in the right-shifted term. -/
theorem phaseMask_commutation_other_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (a b : Qubits 9) (pos : Fin 3) :
    let E := sourceQuestionError S κ L first prep q
    let W := pauliBasisMatrix B (sourceAxes true (phaseAxisIndex true pos)) b
    let D := pauliBasisMatrix B Y a * pauliBasisMatrix B X a - pauliBasisMatrix B F a * pauliBasisMatrix B G a
    E (W * phaseMaskMatrix B a - phaseMaskMatrix B a * W) ≤
      96 * E D + 8829568 * sourceLocalLoss bits ε η + 1232752 * η := by
  let E := sourceQuestionError S κ L first prep q
  let W := pauliBasisMatrix B (sourceAxes true (phaseAxisIndex true pos)) b
  let D := pauliBasisMatrix B Y a * pauliBasisMatrix B X a - pauliBasisMatrix B F a * pauliBasisMatrix B G a
  let δ := sourceLocalLoss bits ε η
  let Δ := phaseMaskMatrix B a
  let Δ' := alternatePhaseMaskMatrix B a
  let T := Δ - Δ'
  let M := W * Δ' - Δ' * W
  have hEq : W * Δ - Δ * W = W * T + M + -(T * W) := by
    simp only [T, M, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hT : E T ≤ 8 * E D + 339584 * δ + 47408 * η :=
    phaseTransfer_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore hHide wire hOut q hFit a
  have hM : E M ≤ 1188608 * δ + 165952 * η :=
    phaseTriple_commutation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide
      wire hOut q hFit true a b pos
  have hI : E (T * W) ≤ 2 * E T + 32 * δ + 12 * η :=
    (phaseTransfer_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide
      wire hOut q hFit a b b true true (phaseAxisIndex true pos) (phaseAxisIndex true pos)).1
  have hSum := sourceQuestionError_add_three_le S κ L first prep q (W * T) M (-(T * W))
  dsimp only at hSum
  have hNeg : sourceQuestionError S κ L first prep q (-(T * W)) =
      sourceQuestionError S κ L first prep q (T * W) := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q (T * W) true
  rw [sourceQuestionError_left_iso S κ L first prep q W T (pauliBasisMatrix_isometry _ _ _), hNeg] at hSum
  change E (W * Δ - Δ * W) ≤ 96 * E D + 8829568 * δ + 1232752 * η
  rw [hEq]
  change E (W * T + M + -(T * W)) ≤ 4 * (E T + E M + E (T * W)) at hSum
  linarith

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPhasePowerMultiply


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def anchorFactors (j : Fin 9) : List ParityFactor :=
  [(Y, coordinateMask j), (Z, coordinateMask j), (X, coordinateMask j)]

theorem product_anchorFactors {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    largeParityProduct B (anchorFactors j) = pauliPhaseOperator B j := by
  simp [anchorFactors, largeParityProduct, pauliPhaseOperator, Matrix.mul_assoc]

theorem largeParityProduct_append {n : ℕ} (B : RoundStep n) (u v : List ParityFactor) :
    largeParityProduct B (u ++ v) = largeParityProduct B u * largeParityProduct B v := by
  induction u with
  | nil => simp [largeParityProduct]
  | cons p u ih =>
    rcases p with ⟨W, a⟩
    simp [largeParityProduct, ih, Matrix.mul_assoc]

private theorem cvqcPrivate19_phasePower_carry_bits (u v : ZMod 4) :
    (u + v).val.testBit 0 = xor (u.val.testBit 0) (v.val.testBit 0) ∧
    (u + v).val.testBit 1 = xor (xor (u.val.testBit 1) (v.val.testBit 1))
      (u.val.testBit 0 && v.val.testBit 0) := by decide +revert

/-- Multiplying the declared phase powers differs from the declared sum only
when the low exponent bits produce a carry. -/
theorem pauliPhasePower_mul_expansion {n : ℕ} (B : RoundStep n) (j : Fin 9) (u v : ZMod 4) :
    let D := pauliPhaseOperator B j
    pauliPhasePower B j u * pauliPhasePower B j v - pauliPhasePower B j (u + v) =
      if u.val.testBit 0 && v.val.testBit 0 then
        answerSign (xor (u.val.testBit 1) (v.val.testBit 1)) • (D * D + 1) else 0 := by
  obtain ⟨hLow, hHigh⟩ := cvqcPrivate19_phasePower_carry_bits u v
  simp only [pauliPhasePower, hLow, hHigh, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  cases u.val.testBit 0 <;> cases v.val.testBit 0 <;>
    cases u.val.testBit 1 <;> cases v.val.testBit 1 <;>
      simp [answerSign, smul_add, sub_eq_add_neg]

/-- The phase-power carry estimate survives an arbitrary finite suffix of
tested native parities. Its only elementary defect is the checked phase square. -/
theorem pauliPhasePower_mul_suffix_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (u v : ZMod 4) (xs : List TestedParity)
    (hSize : (6 + 2 * xs.length) * parityFactorBudget B + 6 ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    let k : ℝ := (2 : ℝ)^xs.length
    let δ := sourceLocalLoss bits ε η
    E ((pauliPhasePower B j u * pauliPhasePower B j v - pauliPhasePower B j (u + v)) *
      largeParityProduct B (xs.map TestedParity.factor)) ≤
        k * (679040 * δ + 94768 * η) + (k - 1) * (32 * δ + 12 * η) := by
  let E := sourceQuestionError S κ L first prep q
  let a := pauliPhaseOperator B j
  let X := largeParityProduct B (xs.map TestedParity.factor)
  let δ := sourceLocalLoss bits ε η
  let k : ℝ := (2 : ℝ)^xs.length
  have hk : 0 ≤ k := by dsimp [k]; positivity
  change E ((pauliPhasePower B j u * pauliPhasePower B j v - pauliPhasePower B j (u + v)) * X) ≤ _
  rw [pauliPhasePower_mul_expansion]
  split
  · simp only [Matrix.smul_mul]
    rw [show E (answerSign (xor (u.val.testBit 1) (v.val.testBit 1)) • ((a * a + 1) * X)) =
      E ((a * a + 1) * X) from sourceQuestionError_sign S κ L first prep q _ _]
    have hBudget : phaseGateBudget B ≤ gates := by
      change 6 * parityFactorBudget B + 6 ≤ gates
      simp only [Nat.add_mul] at hSize
      omega
    have hSq : E (a * a + 1) ≤ 679040 * δ + 94768 * η :=
      pauliPhase_square_of_score S κ L bits first B prep decode ε η hη hChsh hScore
        (hHide.mono hBudget) wire hOut q hFit j
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
      gates hHide wire hOut q hFit (anchorFactors j ++ anchorFactors j) [] true xs hSize
    have hSw : E ((a * a + 1) * X) ≤ k * E (a * a + 1) + (k - 1) * (32 * δ + 12 * η) := by
      simpa only [largeParityProduct_append, product_anchorFactors, largeParityProduct, answerSign, if_true,
        neg_one_smul, sub_neg_eq_add, a, X, E, k, δ] using h
    exact hSw.trans (add_le_add (mul_le_mul_of_nonneg_left hSq hk) le_rfl)
  · rw [Matrix.zero_mul]
    have hEZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    rw [hEZero]
    have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
    have hk₁ : 1 ≤ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hk' : 0 ≤ k - 1 := sub_nonneg.mpr hk₁
    change 0 ≤ k * (679040 * δ + 94768 * η) + (k - 1) * (32 * δ + 12 * η)
    positivity

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationMixedProducts


set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def largeConjugationGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  conjugationGateBudget B + 8 * parityFactorBudget B

/-- The third literal conjugation comparison and the mixed-axis parity
test give the native G/X conjugation relation on every pair of masks. -/
theorem conjugationGX_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeConjugationGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (a b : Qubits 9) :
    let u := mixedParityDifference a b
    let v := mixedParityIntersection a b
    sourceQuestionError S κ L first prep q
      (pauliBasisMatrix B G a * pauliBasisMatrix B X b -
        (pauliBasisMatrix B X u * pauliBasisMatrix B Y v) * pauliBasisMatrix B G a) ≤
      11487616 * sourceLocalLoss bits ε η + 2774864 * η := by
  let axes := mixedFromBits X Y a
  let u := mixedParityDifference a b
  let v := mixedParityIntersection a b
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let G' := pauliBasisMatrix B G a
  let X' := pauliBasisMatrix B X b
  let M := mixedParityMatrix B axes b
  let P := pauliBasisMatrix B X u * pauliBasisMatrix B Y v
  let smallG : Question 9 := .small (.small (.parity (.pure G, a)))
  let smallX : Question 9 := .small (.small (.parity (.pure X, b)))
  let smallM : Question 9 := .small (.small (.parity (.mixed axes, b)))
  let sG := smallAnswerMatrix B smallG
  let sX := smallAnswerMatrix B smallX
  let sM := smallAnswerMatrix B smallM
  let budget := largeConjugationGateBudget B
  let factor := parityFactorBudget B
  have hPos : 0 < B.outW.length := by omega
  have hWide : largeParityGateBudget B + 4 * factor ≤ budget := by
    dsimp only [budget, largeConjugationGateBudget, conjugationGateBudget]
    omega
  have hConj : SourceDifferenceHiding S κ L first prep (conjugationGateBudget B) η :=
    hHide.mono (Nat.le_add_right _ _)
  have hLarge : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η := hHide.mono (by omega)
  have hSmall : SourceDifferenceHiding S κ L first prep (sourceParityGateBudget B) η :=
    hLarge.mono (by unfold sourceParityGateBudget largeParityGateBudget; omega)
  have hG : E (sG - G') ≤ 16 * δ + 4 * η :=
    smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore hSmall hOut q hFit true 2 a
  have hX : E (sX - X') ≤ 16 * δ + 4 * η :=
    smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore hSmall hOut q hFit false 0 b
  have hM : E (sM - M) ≤ 16 * δ + 4 * η :=
    mixedSmallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit a b
  have hP : E (M - P) ≤ 160 * δ + 48 * η :=
    mixedXYParity_product_error_of_score S κ L bits first B prep decode ε η hChsh hScore budget hWide hHide hOut q hFit a b
  have hLift (g : Bool) (j : Fin 3) (mask : Qubits 9) (w z : Layered n)
      (D : Matrix (Qubits n) (Qubits n) ℂ) (hRun : ∀ ψ, runLayered w ψ - runLayered z ψ = D *ᵥ ψ)
      (hSize : numInstr w + numInstr z ≤ 3 * factor) :
      E (D * pauliBasisMatrix B (sourceAxes g j) mask) ≤ 2 * E D + 32 * δ + 12 * η := by
    have hLength : numInstr (pauliBasisWord B (sourceAxes g j) mask) ≤ factor := pauliBasisWord_numInstr_le _ _ _
    have hCap : numInstr w + numInstr z + 2 * numInstr (pauliBasisWord B (sourceAxes g j) mask) ≤ budget := by
      dsimp only [budget, largeConjugationGateBudget]
      omega
    exact largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore budget hHide hOut q hFit g j mask w z D hRun hCap
  have hSmallCap (q' : Question 9) : numInstr (smallAnswerWord B q' hPos) ≤ factor := by
    have hh := smallAnswerWord_numInstr_le B q' hPos
    dsimp only [factor, parityFactorBudget]
    omega
  have hCap (axis : Axis) (mask : Qubits 9) : numInstr (pauliBasisWord B axis mask) ≤ factor := pauliBasisWord_numInstr_le _ _ _
  have hMixCap : numInstr (mixedParityWord B axes b) ≤ factor := mixedParityWord_numInstr_le _ _ _
  have hGShift : E ((sG - G') * X') ≤ 2 * E (sG - G') + 32 * δ + 12 * η := hLift false 0 b
    (smallAnswerWord B smallG hPos) (pauliBasisWord B G a) (sG - G')
    (fun z => by rw [smallAnswerWord_run, pauliBasisWord_run, Matrix.sub_mulVec])
    (by have h₁ := hSmallCap smallG; have h₂ := hCap G a; omega)
  have hMShift : E ((sM - M) * G') ≤ 2 * E (sM - M) + 32 * δ + 12 * η := hLift true 2 a
    (smallAnswerWord B smallM hPos) (mixedParityWord B axes b) (sM - M)
    (fun z => by rw [smallAnswerWord_run, mixedParityWord_run, Matrix.sub_mulVec])
    (by have h₁ := hSmallCap smallM; omega)
  have hPShift : E ((M - P) * G') ≤ 2 * E (M - P) + 32 * δ + 12 * η := hLift true 2 a
    (mixedParityWord B axes b) (largeParityProductWord B [(X, u), (Y, v)]) (M - P)
    (fun z => by rw [mixedParityWord_run, largeParityProductWord_run, Matrix.sub_mulVec]; simp only [M, P, largeParityProduct, mul_one])
    (by
      have hh := largeParityProductWord_numInstr_le B [(X, u), (Y, v)]
      change numInstr (largeParityProductWord B [(X, u), (Y, v)]) ≤ 2 * factor at hh
      omega)
  have hAdd (D F : Matrix (Qubits n) (Qubits n) ℂ) : E (D + F) ≤ 2 * E D + 2 * E F :=
    sourceQuestionError_add_le _ _ _ _ _ _ _ _
  have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
  let e₁ := G' * X' - sG * sX
  let e₂ := sG * sX - sM * sG
  let e₃ := sM * sG - M * G'
  let e₄ := (M - P) * G'
  have h₁ : E e₁ ≤ 160 * δ + 48 * η := by
    have he : e₁ = -((sG - G') * X' + sG * (sX - X')) := by unfold e₁; noncomm_ring
    have hIso : sGᴴ * sG = 1 := smallAnswerMatrix_isometry _ _
    have hh := hAdd ((sG - G') * X') (sG * (sX - X'))
    have hLeft : E (sG * (sX - X')) = E (sX - X') := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
    rw [he, hNeg]
    linarith only [hh, hLeft, hGShift, hG, hX]
  have h₂ : E e₂ ≤ 2871232 * δ + 693512 * η :=
    (conjugationRelations_error_of_score S κ L bits first B prep decode ε η hChsh hScore hConj hComb wire hOut q hFit 2 a b).1
  have h₃ : E e₃ ≤ 160 * δ + 48 * η := by
    have he : e₃ = (sM - M) * G' + sM * (sG - G') := by unfold e₃; noncomm_ring
    have hIso : sMᴴ * sM = 1 := smallAnswerMatrix_isometry _ _
    have hh := hAdd ((sM - M) * G') (sM * (sG - G'))
    have hLeft : E (sM * (sG - G')) = E (sG - G') := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
    rw [he]
    linarith only [hh, hLeft, hMShift, hM, hG]
  have h₄ : E e₄ ≤ 352 * δ + 108 * η := by
    change E ((M - P) * G') ≤ _
    linarith only [hPShift, hP]
  change E (G' * X' - P * G') ≤ _
  rw [show G' * X' - P * G' = (e₁ + e₂) + (e₃ + e₄) by unfold e₁ e₂ e₃ e₄; noncomm_ring]
  linarith only [hAdd (e₁ + e₂) (e₃ + e₄), hAdd e₁ e₂, hAdd e₃ e₄, h₁, h₂, h₃, h₄]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationPureProducts


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem smallLarge_product_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i j : Fin 3) (a b : Qubits 9) :
    let V := pauliBasisMatrix B (sourceAxes group i) a
    let T := pauliBasisMatrix B (sourceAxes group j) b
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group i), a))))
    let W := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group j), b))))
    sourceQuestionError S κ L first prep q (U * W - V * T) ≤ 160 * sourceLocalLoss bits ε η + 48 * η := by
  let V := pauliBasisMatrix B (sourceAxes group i) a
  let T := pauliBasisMatrix B (sourceAxes group j) b
  let U := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group i), a))))
  let W := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group j), b))))
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  have h₁ : E ((U - V) * T) ≤ 64 * δ + 20 * η :=
    smallLarge_error_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide hOut q hFit group i j a b
  have h₂ : E (W - T) ≤ 16 * δ + 4 * η :=
    smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (by unfold largeParityGateBudget sourceParityGateBudget; omega)) hOut q hFit group j b
  have hIso : Uᴴ * U = 1 := smallAnswerMatrix_isometry _ _
  have h : E ((U - V) * T + U * (W - T)) ≤ 2 * E ((U - V) * T) + 2 * E (U * (W - T)) :=
    sourceQuestionError_add_le S κ L first prep q ((U - V) * T) (U * (W - T))
  have hLeft : E (U * (W - T)) = E (W - T) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
  rw [hLeft] at h
  have he : U * W - V * T = (U - V) * T + U * (W - T) := by noncomm_ring
  change E (U * W - V * T) ≤ _
  rw [he]
  linarith only [h, h₁, h₂]

/-- The literal first two conjugation comparisons imply the YX versus FG
relation for the prover's actual nine-output measurements. -/
theorem conjugationYX_FG_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (conjugationGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (pauliBasisMatrix B Y a * pauliBasisMatrix B X a - pauliBasisMatrix B F a * pauliBasisMatrix B G a) ≤
      68910784 * sourceLocalLoss bits ε η + 16644672 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let U (w : Axis) := smallAnswerMatrix B (.small (.small (.parity (.pure w, a))))
  let V (w : Axis) := pauliBasisMatrix B w a
  have hLarge : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η :=
    hHide.mono (by unfold conjugationGateBudget; omega)
  have hPos : 0 < B.outW.length := by omega
  have hIso (w : Axis) : (U w)ᴴ * U w = 1 := smallAnswerMatrix_isometry _ _
  have hSq (w : Axis) : U w * U w = 1 := B.responseSign_square _ _
  have hRel := conjugationRelations_error_of_score S κ L bits first B prep decode ε η hChsh hScore hHide hComb wire hOut q hFit
  have hGX : E (U G * U X - U Y * U G) ≤ 2871232 * δ + 693512 * η := (hRel 1 a a).1
  have hGY : E (U G * U Y - U Y * U F) ≤ 2871232 * δ + 693512 * η := (hRel 0 a a).2
  have hInsert : E ((U G * U Y - U Y * U F) * U G) ≤ 2 * E (U G * U Y - U Y * U F) + 32 * δ + 12 * η := by
    have h := conjugation_product_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide hPos q hFit
      0 a a [.a, .r] [.r, .b] (by decide) .a
    simp only [conjugationWordMatrix, mul_one] at h
    change E ((U G * U Y - U Y * U F) * U G) ≤ 2 * E (U G * U Y - U Y * U F) + 32 * δ + 12 * η at h
    exact h
  have hSmall : E (U Y * U X - U F * U G) ≤ 17227456 * δ + 4161096 * η := by
    let e₁ := U Y * (U G * (U G * U X - U Y * U G))
    let e₂ := U Y * ((U G * U Y - U Y * U F) * U G)
    have he : U Y * U X - U F * U G = e₁ + e₂ := by
      calc
        _ = U Y * (U G * U G) * U X - (U Y * U Y) * U F * U G := by rw [hSq, hSq, mul_one, one_mul]
        _ = _ := by unfold e₁ e₂; noncomm_ring
    have h₁ : E e₁ = E (U G * U X - U Y * U G) := by
      unfold e₁
      calc
        _ = E (U G * (U G * U X - U Y * U G)) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (hIso Y)
        _ = _ := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (hIso G)
    have h₂ : E e₂ = E ((U G * U Y - U Y * U F) * U G) :=
      sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (hIso Y)
    have hh : E (e₁ + e₂) ≤ 2 * E e₁ + 2 * E e₂ := sourceQuestionError_add_le _ _ _ _ _ _ _ _
    rw [he]
    linarith only [hh, h₁, h₂, hGX, hGY, hInsert]
  let e₁ := V Y * V X - U Y * U X
  let e₂ := U Y * U X - U F * U G
  let e₃ := U F * U G - V F * V G
  have hY : E (U Y * U X - V Y * V X) ≤ 160 * δ + 48 * η :=
    smallLarge_product_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit false 1 0 a a
  have h₁ : E e₁ ≤ 160 * δ + 48 * η := by
    have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
      simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
    change E (V Y * V X - U Y * U X) ≤ _
    rwa [← neg_sub (U Y * U X) (V Y * V X), hNeg]
  have h₂ : E e₂ ≤ 17227456 * δ + 4161096 * η := hSmall
  have h₃ : E e₃ ≤ 160 * δ + 48 * η :=
    smallLarge_product_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit true 1 2 a a
  have hA : E (e₁ + e₂) ≤ 2 * E e₁ + 2 * E e₂ := sourceQuestionError_add_le _ _ _ _ _ _ _ _
  have hB : E (e₁ + e₂ + e₃) ≤ 2 * E (e₁ + e₂) + 2 * E e₃ := sourceQuestionError_add_le _ _ _ _ _ _ _ _
  change E (V Y * V X - V F * V G) ≤ _
  rw [show V Y * V X - V F * V G = e₁ + e₂ + e₃ by unfold e₁ e₂ e₃; abel]
  linarith only [hA, hB, h₁, h₂, h₃]

end QSampVerif.HNTest

end


