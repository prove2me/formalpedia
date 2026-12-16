-- Prove2me | Definitions.hex_4d.hex_b9.Def_CVQC_StatePreparation_c577613c51
-- name    : CVQC_StatePreparation_c577613c51
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T22:40:33.268593+00:00
-- url     : https://prove2.me/theorems/4db9b3ca-3bbf-5e08-9a36-7db7e91feb76
-- title:
--   Mixed Pauli normal forms and native parity readout
-- statement:
--   - **HN Mixed Pauli Normal Forms.** A Y normal-form defect stays small after any single tested native large-parity reflection is inserted to its right.
--   - **HN Native Parity Product Projection.** Distinct outcome signs in the compatible left and right eigenspaces force the finite-dimensional overlap to be zero.
--   - **HN Native Square Operators.** All nine actual Magic Square words have the operators in the paper's table, with the physical instruction order accounted for.
--   - **HN Ordered Observable Readouts.** The signed report effect associated with a native observable.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNMixedPauliNormalForms](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMixedPauliNormalForms.lean), [Lem_QSampVerif_HNNativeParityProductProjection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeParityProductProjection.lean), [Lem_QSampVerif_HNNativeSquareOperators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeSquareOperators.lean), [Lem_QSampVerif_HNOrderedObservableReadouts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNOrderedObservableReadouts.lean), [Lem_QSampVerif_HonestSourceEvalReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalReadout.lean), [Lem_QSampVerif_HNHonestJointParityConsistency](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestJointParityConsistency.lean), [Lem_QSampVerif_HNMixedNormalSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMixedNormalSoundness.lean), [Lem_QSampVerif_HNNativeMagicLine](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeMagicLine.lean), [Lem_QSampVerif_HNOddFSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNOddFSoundness.lean), [Lem_QSampVerif_HonestSourceEvalFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalFiber.lean), [Lem_QSampVerif_HNHonestMagicSquare](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestMagicSquare.lean), [Lem_QSampVerif_HNMeasuredPhase](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMeasuredPhase.lean), [Lem_QSampVerif_HNSourceSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceSchedule.lean), [Lem_QSampVerif_HNXYGeneratorNormal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNXYGeneratorNormal.lean), [Lem_QSampVerif_HonestSourceEvalFactorization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalFactorization.lean), [Lem_QSampVerif_HNExactObservablePairs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNExactObservablePairs.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMixedPauliNormalForms.lean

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

import Definitions.hex_12.hex_65.Def_CVQC_StatePreparation_47516077c8
import Definitions.hex_d0.hex_8d.Def_CVQC_StatePreparation_66df4f94f4
import Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMixedPauliNormalForms


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def overlapMask {k : ℕ} (a b : Qubits k) : Qubits k := fun i => a i && b i

def remainderMask {k : ℕ} (a b : Qubits k) : Qubits k := fun i => !(a i) && b i

theorem overlap_remainder_xor {k : ℕ} (a b : Qubits k) :
    (fun i => xor (overlapMask a b i) (remainderMask a b i)) = b := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [overlapMask, remainderMask, ha, hb]

theorem remainder_overlap_xor {k : ℕ} (a b : Qubits k) :
    (fun i => xor (remainderMask a b i) (overlapMask a b i)) = b := by
  funext i
  rw [Bool.xor_comm]
  exact congrFun (overlap_remainder_xor a b) i

theorem overlap_self_dot {k : ℕ} (a b : Qubits k) :
    dotBits (overlapMask a b) a = dotBits a b := by
  unfold dotBits
  apply Finset.sum_congr rfl
  intro i _
  unfold overlapMask
  cases a i <;> cases b i <;> rfl

theorem overlap_parity {k : ℕ} (a b : Qubits k) :
    dotBits (overlapMask a b) (overlapMask a b) = dotBits a b := by
  unfold dotBits overlapMask
  simp only [Bool.and_self]

theorem hammingWeight_overlap_add_remainder {k : ℕ} (a b : Qubits k) :
    hammingWeight (overlapMask a b) + hammingWeight (remainderMask a b) = hammingWeight b := by
  have hWeight (u : Qubits k) :
      hammingWeight u = ∑ i : Fin k, if u i = true then (1 : ℕ) else 0 := by
    unfold hammingWeight
    exact (Finset.sum_boole (fun i : Fin k => u i = true) Finset.univ).symm
  rw [hWeight, hWeight, hWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold overlapMask remainderMask
  cases a i <;> cases b i <;> simp

noncomputable abbrev maskPhase {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :=
  pauliPhasePower B j (hammingWeight a : ZMod 4)

theorem maskPhase_expand {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :
    maskPhase B j a = answerSign (productSign a) •
      (if dotBits a a then pauliPhaseOperator B j else 1) := by
  obtain ⟨hLow, hHigh⟩ := weight_phase_bits a
  simp only [maskPhase, pauliPhasePower, hLow, hHigh]

def maskPhaseFactors (j : Fin 9) (a : Qubits 9) : List ParityFactor :=
  if dotBits a a then anchorFactors j else []

theorem maskPhaseFactors_length (j : Fin 9) (a : Qubits 9) :
    (maskPhaseFactors j a).length ≤ 3 := by
  unfold maskPhaseFactors
  cases dotBits a a <;> simp [anchorFactors]

theorem product_maskPhaseFactors {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :
    answerSign (productSign a) • largeParityProduct B (maskPhaseFactors j a) = maskPhase B j a := by
  rw [maskPhase_expand, maskPhaseFactors]
  cases dotBits a a <;> simp [largeParityProduct, product_anchorFactors]

def mixedNormalGateBudget {n : ℕ} (B : RoundStep n) : ℕ := 16 * parityFactorBudget B + 6

theorem phaseTransferGateBudget_le_mixedNormal {n : ℕ} (B : RoundStep n) :
    phaseTransferGateBudget B ≤ mixedNormalGateBudget B := by
  unfold phaseTransferGateBudget mixedNormalGateBudget
  omega

noncomputable def mixedGXDefect {n : ℕ} (B : RoundStep n) (a b : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B G a * pauliBasisMatrix B X b -
    pauliBasisMatrix B X (remainderMask a b) * pauliBasisMatrix B Y (overlapMask a b) * pauliBasisMatrix B G a

noncomputable def mixedGXNormalDefect {n : ℕ} (B : RoundStep n) (j : Fin 9) (a b : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B G a * pauliBasisMatrix B X b -
    answerSign (dotBits a b) • (maskPhase B j (overlapMask a b) * pauliBasisMatrix B X b *
      pauliBasisMatrix B G a * pauliBasisMatrix B Z (overlapMask a b))

private theorem cvqcPrivate1_sourceQuestionError_neg {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (D : Matrix (Qubits n) (Qubits n) ℂ) :
    sourceQuestionError S κ L first prep q (-D) = sourceQuestionError S κ L first prep q D := by
  simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true

private theorem cvqcPrivate1_sourceQuestionError_add_four_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (D₁ D₂ D₃ D₄ : Matrix (Qubits n) (Qubits n) ℂ) :
    let E := sourceQuestionError S κ L first prep q
    E (D₁ + D₂ + (D₃ + D₄)) ≤ 4 * (E D₁ + E D₂ + E D₃ + E D₄) := by
  have h₁ := sourceQuestionError_add_le S κ L first prep q D₁ D₂
  have h₂ := sourceQuestionError_add_le S κ L first prep q D₃ D₄
  have h := sourceQuestionError_add_le S κ L first prep q (D₁ + D₂) (D₃ + D₄)
  dsimp only at h₁ h₂ h ⊢
  linarith

/-- A Y normal-form defect stays small after any single tested native
large-parity reflection is inserted to its right. -/
theorem yNormal_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedNormalGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a b : Qubits 9) (group : Bool) (i : Fin 3) :
    let E := sourceQuestionError S κ L first prep q
    let Yₐ := pauliBasisMatrix B Y a
    let Pₐ := maskPhase B j a * pauliBasisMatrix B X a * pauliBasisMatrix B Z a
    E ((Yₐ - Pₐ) * pauliBasisMatrix B (sourceAxes group i) b) ≤ 339808 * sourceLocalLoss bits ε η + 47436 * η := by
  let E := sourceQuestionError S κ L first prep q
  let Yₐ := pauliBasisMatrix B Y a
  let Pₐ := maskPhase B j a * pauliBasisMatrix B X a * pauliBasisMatrix B Z a
  have hDef : compiledPauliMatrix B j (ExtendedPauli.yWord a) = Pₐ := by
    rw [compiledPauliMatrix_yWord]
    simp only [Pₐ, maskPhase_expand, Matrix.smul_mul]
  have hY := compiledPauliMatrix_yWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    (hHide.mono ((phaseGateBudget_le_transfer B).trans (phaseTransferGateBudget_le_mixedNormal B)))
    wire hOut q hFit j a
  rw [hDef, ← neg_sub Yₐ Pₐ, cvqcPrivate1_sourceQuestionError_neg] at hY
  have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
    (mixedNormalGateBudget B) hHide wire hOut q hFit [(Y, a)]
    (maskPhaseFactors j a ++ [(X, a), (Z, a)]) (productSign a) [(group, i, b)] (by
      have hl := maskPhaseFactors_length j a
      have hm := Nat.mul_le_mul_right (parityFactorBudget B) (show (maskPhaseFactors j a).length ≤ 3 from hl)
      unfold mixedNormalGateBudget
      simp only [List.length_cons, List.length_nil, List.length_append, Nat.add_mul]
      omega)
  have hP : answerSign (productSign a) • largeParityProduct B (maskPhaseFactors j a ++ [(X, a), (Z, a)]) = Pₐ := by
    rw [largeParityProduct_append, ← Matrix.smul_mul, product_maskPhaseFactors B j a]
    simp only [Pₐ, largeParityProduct, Matrix.mul_one, Matrix.mul_assoc]
  dsimp only at h
  rw [hP] at h
  norm_num [TestedParity.factor, largeParityProduct, Matrix.mul_one] at h
  change E ((Yₐ - Pₐ) * pauliBasisMatrix B (sourceAxes group i) b) ≤ _
  linarith only [h, hY]

set_option maxHeartbeats 800000 in
/-- The first mixed normal form of Lemma 4.19. The right side isolates
the source conjugation defect for the mixed G/X pair. -/
theorem mixedGXNormal_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedNormalGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a b : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    E (mixedGXNormalDefect B j a b) ≤ 4 * E (mixedGXDefect B a b) + 39565312 * δ + 5524224 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let c := overlapMask a b
  let d := remainderMask a b
  let X₀ := pauliBasisMatrix (k := 9) B X
  let Z₀ := pauliBasisMatrix (k := 9) B Z
  let Yc := pauliBasisMatrix B Y c
  let Ga := pauliBasisMatrix B G a
  let P := maskPhase B j c
  let Δ := pauliPhaseOperator B j
  let s := answerSign (dotBits a b)
  let D := mixedGXDefect B a b
  let U := (Yc - P * X₀ c * Z₀ c) * Ga
  let V := (X₀ d * P - P * X₀ d) * X₀ c * Z₀ c * Ga
  let W := Z₀ c * Ga - s • (Ga * Z₀ c)
  have hEq : mixedGXNormalDefect B j a b = D + X₀ d * U + (V + P * (X₀ b * W)) := by
    have hX : X₀ d * X₀ c = X₀ b := by
      dsimp only [X₀]
      rw [pauliBasisMatrix_xor, remainder_overlap_xor a b]
    have hAssoc : P * (X₀ d * (X₀ c * (Z₀ c * Ga))) = P * (X₀ b * (Z₀ c * Ga)) := by
      rw [← Matrix.mul_assoc (X₀ d) (X₀ c), hX]
    simp only [D, mixedGXDefect, mixedGXNormalDefect, U, V, W, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
    rw [hAssoc]
    abel
  have hU : E (X₀ d * U) ≤ 339808 * δ + 47436 * η := by
    change sourceQuestionError S κ L first prep q (X₀ d * U) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _ (pauliBasisMatrix_isometry B X d)]
    exact yNormal_insert_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide
      wire hOut q hFit j c a true 2
  have hV : E V ≤ 9509088 * δ + 1327700 * η := by
    have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
    dsimp only [V, P]
    rw [maskPhase_expand]
    by_cases ho : dotBits c c
    · simp only [ho, if_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      let R := X₀ d * Δ - Δ * X₀ d
      change E (answerSign (productSign c) • (R * X₀ c * Z₀ c * Ga)) ≤ _
      rw [show E (answerSign (productSign c) • (R * X₀ c * Z₀ c * Ga)) =
        E (R * X₀ c * Z₀ c * Ga) from sourceQuestionError_sign S κ L first prep q _ _]
      have hR : E R ≤ 1188608 * δ + 165952 * η :=
        phaseTriple_commutation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
          (hHide.mono (phaseTransferGateBudget_le_mixedNormal B)) wire hOut q hFit false (coordinateMask j) d 2
      have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
        (mixedNormalGateBudget B) hHide wire hOut q hFit
        ([(X, d)] ++ anchorFactors j) (anchorFactors j ++ [(X, d)]) false
        [(false, 0, c), (false, 2, c), (true, 2, a)] (by
          change 14 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
          omega)
      have hSw : E (R * X₀ c * Z₀ c * Ga) ≤ 8 * E R + 224 * δ + 84 * η := by
        dsimp only at h
        simp only [largeParityProduct_append, product_anchorFactors, largeParityProduct, Matrix.mul_one,
          List.map_cons, List.map_nil, show TestedParity.factor (false, 0, c) = (X, c) from rfl,
          show TestedParity.factor (false, 2, c) = (Z, c) from rfl,
          show TestedParity.factor (true, 2, a) = (G, a) from rfl,
          show answerSign false = 1 from rfl, one_smul, List.length_cons, List.length_nil] at h
        change E (R * (X₀ c * (Z₀ c * Ga))) ≤ (2 : ℝ)^3 * E R + ((2 : ℝ)^3 - 1) * (32 * δ + 12 * η) at h
        norm_num at h
        simp only [Matrix.mul_assoc]
        linarith only [h]
      change E (R * X₀ c * Z₀ c * Ga) ≤ _
      linarith
    · simp only [Bool.not_eq_true] at ho
      simp only [ho, Bool.false_eq_true, if_false, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        sub_self, Matrix.zero_mul]
      have hZero : sourceQuestionError S κ L first prep q (0 : Matrix (Qubits n) (Qubits n) ℂ) = 0 := by
        simp [sourceQuestionError, bornWeight]
      change sourceQuestionError S κ L first prep q 0 ≤ _
      rw [hZero]
      positivity
  have hW : E (P * (X₀ b * W)) ≤ 42432 * δ + 5920 * η := by
    change sourceQuestionError S κ L first prep q (P * (X₀ b * W)) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _
      (pauliPhasePower_isometry B j _), sourceQuestionError_left_iso S κ L first prep q _ _
      (pauliBasisMatrix_isometry B X b)]
    have h := largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono ((largeParityGateBudget_le_transfer B hOut).trans (phaseTransferGateBudget_le_mixedNormal B)))
      wire hOut q hFit true 0 2 (by decide) c a
    simpa only [W, s, Z₀, Ga, show sourceAxes true 0 = Z from rfl, show sourceAxes true 2 = G from rfl,
      show dotBits c a = dotBits a b from overlap_self_dot a b] using h
  have hSum : E (D + X₀ d * U + (V + P * (X₀ b * W))) ≤
      4 * (E D + E (X₀ d * U) + E V + E (P * (X₀ b * W))) :=
    cvqcPrivate1_sourceQuestionError_add_four_le S κ L first prep q D (X₀ d * U) V (P * (X₀ b * W))
  change E (mixedGXNormalDefect B j a b) ≤ 4 * E D + 39565312 * δ + 5524224 * η
  rw [hEq]
  linarith

theorem overlap_mask_xor {k : ℕ} (a b : Qubits k) :
    (fun j => xor (overlapMask a b j) (b j)) = remainderMask a b := by
  funext j
  cases ha : a j <;> cases hb : b j <;> simp [overlapMask, remainderMask, ha, hb]

/-- The exact exponent arithmetic in the second mixed normal form, including
the signed interchange from the first mixed formula. -/
theorem maskPhase_remainder_add_even {n : ℕ} (B : RoundStep n) (j : Fin 9) (a b : Qubits 9) :
    let p := dotBits a b
    let c := overlapMask a b
    let d := remainderMask a b
    answerSign p • pauliPhasePower B j ((hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4)) =
      maskPhase B j d := by
  let p := dotBits a b
  let c := overlapMask a b
  let d := remainderMask a b
  have hTwice (t : ZMod 4) : t + t + (if t.val.testBit 0 then 2 else 0) = 0 := by decide +revert
  have hLow : (hammingWeight c : ZMod 4).val.testBit 0 = p :=
    (weight_phase_bits c).1.trans (overlap_parity a b)
  have hWeight : (hammingWeight b : ZMod 4) = (hammingWeight c : ZMod 4) + (hammingWeight d : ZMod 4) := by
    rw [← Nat.cast_add, hammingWeight_overlap_add_remainder]
  have hC : (hammingWeight c : ZMod 4) + (hammingWeight c : ZMod 4) + (if p then 2 else 0) = 0 := by
    rw [← hLow]
    exact hTwice _
  have hSum : (hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4) + (if p then 2 else 0) =
      (hammingWeight d : ZMod 4) := by
    rw [hWeight]
    calc
      _ = (hammingWeight d : ZMod 4) +
          ((hammingWeight c : ZMod 4) + (hammingWeight c : ZMod 4) + (if p then 2 else 0)) := by abel
      _ = _ := by rw [hC, add_zero]
  change answerSign p • pauliPhasePower B j ((hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4)) =
    maskPhase B j d
  rw [← pauliPhasePower_add_even, hSum]

noncomputable def mixedGYNormalDefect {n : ℕ} (B : RoundStep n) (j : Fin 9) (a b : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B G a * pauliBasisMatrix B Y b -
    maskPhase B j (remainderMask a b) * pauliBasisMatrix B X b *
      pauliBasisMatrix B G a * pauliBasisMatrix B Z (remainderMask a b)

set_option maxHeartbeats 800000 in
/-- The second mixed normal form of Lemma 4.19. Its two mixed source errors
are the independently tested G/X exchange and YX/FG comparison. -/
theorem mixedGYNormal_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedNormalGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a b : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let e := coordinateMask j
    let C := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
    E (mixedGYNormalDefect B j a b) ≤
      32 * E (mixedGXDefect B a b) + 1536 * E C + 480205824 * δ + 67045776 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let e := coordinateMask j
  let C := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
  let c := overlapMask a b
  let d := remainderMask a b
  let Δ := pauliPhaseOperator B j
  let Ga := pauliBasisMatrix B G a
  let Xb := pauliBasisMatrix B X b
  let Yb := pauliBasisMatrix B Y b
  let Zb := pauliBasisMatrix B Z b
  let Zc := pauliBasisMatrix B Z c
  let Zd := pauliBasisMatrix B Z d
  let Pb := maskPhase B j b
  let Pc := maskPhase B j c
  let Pd := maskPhase B j d
  let s := answerSign (dotBits a b)
  let R := mixedGXNormalDefect B j a b
  let U := Ga * (Yb - Pb * Xb * Zb)
  let V := (Ga * Pb - Pb * Ga) * Xb * Zb
  let W := Pb * (R * Zb)
  let T := (s • (Pb * Pc) - Pd) * (Xb * (Ga * Zd))
  have hEq : mixedGYNormalDefect B j a b = U + V + (W + T) := by
    have hZ : Zc * Zb = Zd := by
      dsimp only [Zc, Zb, Zd]
      rw [pauliBasisMatrix_xor, overlap_mask_xor]
    change Ga * Yb - Pd * Xb * Ga * Zd = _
    simp only [U, V, W, T, R, mixedGXNormalDefect, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [show pauliBasisMatrix B Z (overlapMask a b) * Zb = Zd from hZ]
    dsimp only [Ga, Xb, Pc, s, c]
    abel
  have hU : E U ≤ 169888 * δ + 23712 * η := by
    change sourceQuestionError S κ L first prep q (Ga * (Yb - Pb * Xb * Zb)) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _ (pauliBasisMatrix_isometry B G a),
      ← neg_sub (Pb * Xb * Zb) Yb, cvqcPrivate1_sourceQuestionError_neg]
    have hY := compiledPauliMatrix_yWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono ((phaseGateBudget_le_transfer B).trans (phaseTransferGateBudget_le_mixedNormal B)))
      wire hOut q hFit j b
    rw [compiledPauliMatrix_yWord] at hY
    simpa only [Pb, maskPhase_expand, Matrix.smul_mul, Yb, Xb, Zb] using hY
  have hV : E V ≤ 384 * E C + 35318368 * δ + 4931044 * η := by
    dsimp only [V, Pb]
    rw [maskPhase_expand]
    by_cases ho : dotBits b b
    · let F := Ga * Δ - Δ * Ga
      simp only [ho, if_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      change sourceQuestionError S κ L first prep q (answerSign (productSign b) • (F * Xb * Zb)) ≤ _
      rw [sourceQuestionError_sign]
      have hF : E F ≤ 96 * E C + 8829568 * δ + 1232752 * η :=
        phaseMask_commutation_other_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
          (hHide.mono (phaseTransferGateBudget_le_mixedNormal B)) wire hOut q hFit e a 2
      have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
        (mixedNormalGateBudget B) hHide wire hOut q hFit
        ([(G, a)] ++ anchorFactors j) (anchorFactors j ++ [(G, a)]) false
        [(false, 0, b), (false, 2, b)] (by
          change 12 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
          omega)
      have hSw : E (F * Xb * Zb) ≤ 4 * E F + 96 * δ + 36 * η := by
        dsimp only at h
        simp only [largeParityProduct_append, product_anchorFactors, largeParityProduct, Matrix.mul_one,
          List.map_cons, List.map_nil, show TestedParity.factor (false, 0, b) = (X, b) from rfl,
          show TestedParity.factor (false, 2, b) = (Z, b) from rfl,
          show answerSign false = 1 from rfl, one_smul, List.length_cons, List.length_nil] at h
        change E (F * (Xb * Zb)) ≤ (2 : ℝ)^2 * E F + ((2 : ℝ)^2 - 1) * (32 * δ + 12 * η) at h
        norm_num at h
        rw [Matrix.mul_assoc]
        linarith only [h]
      change E (F * Xb * Zb) ≤ _
      linarith
    · simp only [Bool.not_eq_true] at ho
      simp only [ho, Bool.false_eq_true, if_false, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_mul]
      change E 0 ≤ _
      have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
      have hC : 0 ≤ E C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
      rw [hZero]
      positivity
  have hW : E W ≤ 8 * E (mixedGXDefect B a b) + 79130656 * δ + 11048460 * η := by
    change sourceQuestionError S κ L first prep q (Pb * (R * Zb)) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _ (pauliPhasePower_isometry B j _)]
    have hR : E R ≤ 4 * E (mixedGXDefect B a b) + 39565312 * δ + 5524224 * η :=
      mixedGXNormal_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide
        wire hOut q hFit j a b
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
      (mixedNormalGateBudget B) hHide wire hOut q hFit [(G, a), (X, b)]
      (maskPhaseFactors j c ++ [(X, b), (G, a), (Z, c)]) (xor (dotBits a b) (productSign c)) [(false, 2, b)] (by
        have hlen := Nat.mul_le_mul_right (parityFactorBudget B) (maskPhaseFactors_length j c)
        unfold mixedNormalGateBudget
        simp only [List.length_cons, List.length_nil, List.length_append, Nat.add_mul]
        omega)
    have hPart : answerSign (xor (dotBits a b) (productSign c)) •
        largeParityProduct B (maskPhaseFactors j c ++ [(X, b), (G, a), (Z, c)]) =
        s • (Pc * Xb * Ga * Zc) := by
      rw [answerSign_xor, ← smul_smul, largeParityProduct_append, ← Matrix.smul_mul, product_maskPhaseFactors]
      simp only [largeParityProduct, Matrix.mul_one, Matrix.mul_assoc, s, Pc, Xb, Ga, Zc]
    dsimp only at h
    rw [hPart] at h
    simp only [List.map_cons, List.map_nil, show TestedParity.factor (false, 2, b) = (Z, b) from rfl,
      largeParityProduct, Matrix.mul_one, List.length_cons, List.length_nil] at h
    change E (R * Zb) ≤ (2 : ℝ)^1 * E R + ((2 : ℝ)^1 - 1) * (32 * δ + 12 * η) at h
    norm_num at h
    change E (R * Zb) ≤ _
    linarith
  have hT : E T ≤ 5432544 * δ + 758228 * η := by
    have hExact : s • pauliPhasePower B j ((hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4)) = Pd :=
      maskPhase_remainder_add_even B j a b
    have h := pauliPhasePower_mul_suffix_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (mixedNormalGateBudget B) hHide wire hOut q hFit j (hammingWeight b) (hammingWeight c)
      [(false, 0, b), (true, 2, a), (false, 2, d)] (by
        change 12 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
        omega)
    dsimp only at h
    simp only [List.map_cons, List.map_nil, show TestedParity.factor (false, 0, b) = (X, b) from rfl,
      show TestedParity.factor (true, 2, a) = (G, a) from rfl,
      show TestedParity.factor (false, 2, d) = (Z, d) from rfl,
      largeParityProduct, Matrix.mul_one, List.length_cons, List.length_nil] at h
    let Pbc := pauliPhasePower B j ((hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4))
    change E ((Pb * Pc - Pbc) * (Xb * (Ga * Zd))) ≤
      (2 : ℝ)^3 * (679040 * δ + 94768 * η) + ((2 : ℝ)^3 - 1) * (32 * δ + 12 * η) at h
    change sourceQuestionError S κ L first prep q ((s • (Pb * Pc) - Pd) * (Xb * (Ga * Zd))) ≤ _
    rw [← hExact, ← smul_sub, Matrix.smul_mul, sourceQuestionError_sign]
    change E ((Pb * Pc - Pbc) * (Xb * (Ga * Zd))) ≤ _
    norm_num at h
    linarith
  have hSum : E (U + V + (W + T)) ≤ 4 * (E U + E V + E W + E T) :=
    cvqcPrivate1_sourceQuestionError_add_four_le S κ L first prep q U V W T
  change E (mixedGYNormalDefect B j a b) ≤
    32 * E (mixedGXDefect B a b) + 1536 * E C + 480205824 * δ + 67045776 * η
  rw [hEq]
  linarith

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeParityProductProjection


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

theorem parityWithAux_swap (p q : ParityLabel 9) (s : ℂ)
    (h : parityMatrix p.1 p.2 * parityMatrix q.1 q.2 =
      s • (parityMatrix q.1 q.2 * parityMatrix p.1 p.2)) :
    parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      s • (parityWithAux q.1 q.2 * parityWithAux p.1 p.2) := by
  simp only [parityWithAux_tensor, ← liftBankMatrix_mul, h, liftBankMatrix_smul]

theorem parityWithAux_product (p q r : ParityLabel 9) (s : ℂ)
    (h : parityMatrix p.1 p.2 * parityMatrix q.1 q.2 = s • parityMatrix r.1 r.2) :
    parityWithAux p.1 p.2 * parityWithAux q.1 q.2 = s • parityWithAux r.1 r.2 := by
  simp only [parityWithAux_tensor, ← liftBankMatrix_mul, h, liftBankMatrix_smul]

theorem parityWithAux_commute_of_product (p q r : ParityLabel 9) (s : Bool)
    (h : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 = answerSign s • parityWithAux r.1 r.2) :
    parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2 := by
  have hAdj := congrArg Matrix.conjTranspose h
  have hSign : star (answerSign s) = answerSign s := by cases s <;> simp [answerSign]
  rw [Matrix.conjTranspose_mul, parityWithAux_hermitian, parityWithAux_hermitian,
    Matrix.conjTranspose_smul, hSign, parityWithAux_hermitian] at hAdj
  exact h.trans hAdj.symm

theorem parityProjector_eigen (p : ParityLabel 9) (a : Bool) :
    parityWithAux p.1 p.2 * parityProjector p.1 p.2 a = answerSign a • parityProjector p.1 p.2 a := by
  have h := parityWithAux_square p.1 p.2
  cases a
  · simp only [parityProjector, answerSign, Bool.false_eq_true, if_false, if_true, one_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, h, add_comm]
  · simp only [parityProjector, answerSign, if_true, neg_one_smul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_neg, h, smul_neg]
    module

theorem parityWithAux_commutes_projector (p q : ParityLabel 9) (a : Bool)
    (h : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    parityWithAux p.1 p.2 * parityProjector q.1 q.2 a =
      parityProjector q.1 q.2 a * parityWithAux p.1 p.2 := by
  simp only [parityProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, h]

theorem parityProjectors_commute (p q : ParityLabel 9) (a b : Bool)
    (h : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    parityProjector p.1 p.2 a * parityProjector q.1 q.2 b =
      parityProjector q.1 q.2 b * parityProjector p.1 p.2 a := by
  let Q := parityProjector q.1 q.2 b
  change parityProjector p.1 p.2 a * Q = Q * parityProjector p.1 p.2 a
  have hQ : parityWithAux p.1 p.2 * Q = Q * parityWithAux p.1 p.2 :=
    parityWithAux_commutes_projector p q b h
  unfold parityProjector
  change ((2 : ℂ)⁻¹ • (1 + answerSign a • parityWithAux p.1 p.2)) * Q =
    Q * ((2 : ℂ)⁻¹ • (1 + answerSign a • parityWithAux p.1 p.2))
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hQ]

theorem jointParity_eigen_first (p q : ParityLabel 9) (a b : Bool) :
    parityWithAux p.1 p.2 * (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) =
      answerSign a • (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) := by
  rw [← Matrix.mul_assoc, parityProjector_eigen, Matrix.smul_mul]

theorem jointParity_eigen_second (p q : ParityLabel 9) (a b : Bool)
    (h : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    parityWithAux q.1 q.2 * (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) =
      answerSign b • (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) := by
  rw [← Matrix.mul_assoc, parityWithAux_commutes_projector q p a h.symm, Matrix.mul_assoc,
    parityProjector_eigen, Matrix.mul_smul]

theorem jointParity_eigen_product (p q r : ParityLabel 9) (a b s : Bool)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2)
    (hProd : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 = answerSign s • parityWithAux r.1 r.2) :
    parityWithAux r.1 r.2 * (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) =
      answerSign (xor s (xor a b)) • (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) := by
  let J := parityProjector p.1 p.2 a * parityProjector q.1 q.2 b
  have hJ : (parityWithAux p.1 p.2 * parityWithAux q.1 q.2) * J =
      (answerSign a * answerSign b) • J := by
    change (parityWithAux p.1 p.2 * parityWithAux q.1 q.2) *
      (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) = _
    rw [Matrix.mul_assoc, jointParity_eigen_second p q a b hComm, Matrix.mul_smul, jointParity_eigen_first,
      smul_smul, mul_comm (answerSign b)]
  have hS : answerSign s * answerSign s = 1 := by cases s <;> simp [answerSign]
  rw [hProd, Matrix.smul_mul] at hJ
  change parityWithAux r.1 r.2 * J = _
  calc
    _ = answerSign s • (answerSign s • (parityWithAux r.1 r.2 * J)) := by rw [smul_smul, hS, one_smul]
    _ = _ := by rw [hJ, smul_smul, answerSign_xor, answerSign_xor]

/-- Distinct outcome signs in the compatible left and right eigenspaces
force the finite-dimensional overlap to be zero. -/
theorem left_right_eigenspaces_zero {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (O J : Matrix ι ι ℂ) (a b : Bool)
    (hv : v ᵥ* O = answerSign a • v) (hJ : O * J = answerSign b • J) (hne : a ≠ b) :
    v ᵥ* J = 0 := by
  have h := calc
    answerSign a • (v ᵥ* J) = (v ᵥ* O) ᵥ* J := by rw [hv, Matrix.smul_vecMul]
    _ = v ᵥ* (O * J) := Matrix.vecMul_vecMul ..
    _ = answerSign b • (v ᵥ* J) := by rw [hJ, Matrix.vecMul_smul]
  have hz : answerSign a - answerSign b ≠ 0 := by
    cases a <;> cases b <;> first | contradiction | norm_num [answerSign]
  exact (smul_eq_zero.mp (show (answerSign a - answerSign b) • (v ᵥ* J) = 0 by
    rw [sub_smul, h, sub_self])).resolve_left hz

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeSquareOperators


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate3_hFit : 11 ≤ observableWidth := by decide
private abbrev cvqcPrivate3_Operator := Matrix (Qubits 11) (Qubits 11) ℂ

private theorem cvqcPrivate3_live_append (u v : List (Instr observableWidth)) (A B : cvqcPrivate3_Operator)
    (ha : ∀ ψ : QState 11, runLayer u (auxiliarySeed cvqcPrivate3_hFit ψ) = auxiliarySeed cvqcPrivate3_hFit (A *ᵥ ψ))
    (hb : ∀ ψ : QState 11, runLayer v (auxiliarySeed cvqcPrivate3_hFit ψ) = auxiliarySeed cvqcPrivate3_hFit (B *ᵥ ψ))
    (ψ : QState 11) :
    runLayer (u ++ v) (auxiliarySeed cvqcPrivate3_hFit ψ) = auxiliarySeed cvqcPrivate3_hFit ((B * A) *ᵥ ψ) := by
  have he : runLayer (u ++ v) (auxiliarySeed cvqcPrivate3_hFit ψ) =
      runLayer v (runLayer u (auxiliarySeed cvqcPrivate3_hFit ψ)) := List.foldl_append ..
  rw [he, ha, hb, Matrix.mulVec_mulVec]

/-- All nine actual Magic Square words have the operators in the paper's
table, with the physical instruction order accounted for. -/
theorem observableMatrix_square (a b : Small 9) (r c : Fin 3) :
    observableMatrix (.magic a b r c) =
      squareOperators (observableMatrix (.small a)) (observableMatrix (.small b))
        (sourceAuxX squareFlag) (sourceAuxZ squareFlag) r c := by
  let A := observableMatrix (.small a)
  let B := observableMatrix (.small b)
  let X := sourceAuxX squareFlag
  let Z := sourceAuxZ squareFlag
  have hA (ψ : QState 11) : runLayer (smallWord a) (auxiliarySeed cvqcPrivate3_hFit ψ) = auxiliarySeed cvqcPrivate3_hFit (A *ᵥ ψ) :=
    observableMatrix_run (.small a) ψ
  have hB (ψ : QState 11) : runLayer (smallWord b) (auxiliarySeed cvqcPrivate3_hFit ψ) = auxiliarySeed cvqcPrivate3_hFit (B *ᵥ ψ) :=
    observableMatrix_run (.small b) ψ
  have hX (ψ : QState 11) : runLayer [.x squareWire] (auxiliarySeed cvqcPrivate3_hFit ψ) = auxiliarySeed cvqcPrivate3_hFit (X *ᵥ ψ) := by
    have h := observableMatrix_run (.magic a b 0 0) ψ
    rwa [observableMatrix_squareX] at h
  have hZ (ψ : QState 11) : runLayer [.s squareWire, .s squareWire] (auxiliarySeed cvqcPrivate3_hFit ψ) =
      auxiliarySeed cvqcPrivate3_hFit (Z *ᵥ ψ) := by
    have h := observableMatrix_run (.magic a b 1 1) ψ
    rwa [observableMatrix_squareZ] at h
  have hXA := cvqcPrivate3_live_append _ _ X A hX hA
  have hXB := cvqcPrivate3_live_append _ _ X B hX hB
  have hBZ := cvqcPrivate3_live_append _ _ B Z hB hZ
  have hAZ := cvqcPrivate3_live_append _ _ A Z hA hZ
  fin_cases r <;> fin_cases c
  · exact observableMatrix_squareX a b
  · rfl
  · exact observableMatrix_eq_of_run _ _ hXA
  · rfl
  · exact observableMatrix_squareZ a b
  · exact observableMatrix_eq_of_run _ _ hBZ
  · exact observableMatrix_eq_of_run _ _ hXB
  · exact observableMatrix_eq_of_run _ _ hAZ
  · exact observableMatrix_eq_of_run _ _ (cvqcPrivate3_live_append _ _ (B * X) (Z * A) hXB hAZ)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNOrderedObservableReadouts


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

abbrev ObservableJob := Fin 9 × Observable 9

private abbrev cvqcPrivate4_dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb (by decide)
private abbrev cvqcPrivate4_writeBank := secondLayout.report

/-- The signed report effect associated with a native observable. -/
def observableProjector (q : Observable 9) (s : Bool) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  (2 : ℂ)⁻¹ • (1 + answerSign s • observableMatrix q)

private def cvqcPrivate4_operation (p : ObservableJob) : Layered secondBodyWidth :=
  wordMeasurement (secondLayout.slot p.1) (observableWord p.2)

/-- Apply the chosen native observable probes in chronological order. -/
def observableReadouts (jobs : List ObservableJob) : Layered secondBodyWidth :=
  jobs.flatMap cvqcPrivate4_operation

def observableReadoutWires (jobs : List ObservableJob) : List (Fin secondBodyWidth) :=
  jobs.map fun p => cvqcPrivate4_writeBank p.1

def observableReadoutClean (jobs : List ObservableJob) (x : Qubits secondBodyWidth) : Prop :=
  ∀ j : Fin secondBodyWidth, 11 ≤ j.val → j ∉ observableReadoutWires jobs → x j = false

/-- The recorded data projection is the ordered product corresponding to
the native instructions and their actual outcome bits. -/
def observableReadoutProduct (jobs : List ObservableJob) (x : Qubits secondBodyWidth) :
    Matrix (Qubits 11) (Qubits 11) ℂ :=
  jobs.foldl (fun M p => observableProjector p.2 (x (cvqcPrivate4_writeBank p.1)) * M) 1

private theorem cvqcPrivate4_readoutProduct_same {jobs : List ObservableJob} (x y : Qubits secondBodyWidth)
    (h : ∀ j ∈ observableReadoutWires jobs, x j = y j) :
    observableReadoutProduct jobs x = observableReadoutProduct jobs y := by
  unfold observableReadoutProduct
  let R (z : Qubits secondBodyWidth) (M : Matrix (Qubits 11) (Qubits 11) ℂ) (p : ObservableJob) :=
    observableProjector p.2 (z (cvqcPrivate4_writeBank p.1)) * M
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

private theorem cvqcPrivate4_replace_active_work (x : Qubits secondBodyWidth) (u : Qubits 11)
    (j : Fin secondBodyWidth) (hj : 11 ≤ j.val) : Steane.replaceBits cvqcPrivate4_dataPrefix x u j = x j := by
  apply Steane.replaceBits_outside
  rintro ⟨i, he⟩
  have hval := congrArg Fin.val he
  change i.val = j.val at hval
  have hi := i.isLt
  omega

/-- Distinct target report slots give exactly the ordered product of the
data projectors, with the original zero-workspace constraints. -/
theorem observableReadouts_run (jobs : List ObservableJob) (hn : (observableReadoutWires jobs).Nodup)
    (ψ : QState 11) (x : Qubits secondBodyWidth) :
    runLayered (observableReadouts jobs) (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ) x =
      if observableReadoutClean jobs x then (observableReadoutProduct jobs x *ᵥ ψ) (x ∘ cvqcPrivate4_dataPrefix) else 0 := by
  induction jobs using List.reverseRecOn generalizing x with
  | nil =>
    have h : observableReadoutClean [] x ↔ ∀ j : Fin secondBodyWidth, 11 ≤ j.val → x j = false := by
      simp [observableReadoutClean, observableReadoutWires]
    change auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ x = if observableReadoutClean [] x then (1 *ᵥ ψ) (x ∘ cvqcPrivate4_dataPrefix) else 0
    rw [Matrix.one_mulVec]
    exact if_congr h.symm rfl rfl
  | append_singleton jobs p ih =>
    let L := secondLayout.slot p.1
    let w := observableWord p.2
    let read := cvqcPrivate4_writeBank p.1
    let y := Function.update x read false
    let φ := runLayered (observableReadouts jobs) (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ)
    have hWritten : observableReadoutWires (jobs ++ [p]) = observableReadoutWires jobs ++ [read] := by simp [observableReadoutWires, read]
    rw [hWritten] at hn
    have hOld := (List.nodup_append.mp hn).1
    have hNot : read ∉ observableReadoutWires jobs :=
      fun hm => (List.nodup_append.mp hn).2.2 read hm read (by simp) rfl
    have hRead : 11 ≤ read.val := by change 11 ≤ 12 + p.1.val; omega
    have hWrittenHigh (j : Fin secondBodyWidth) (hj : j ∈ observableReadoutWires jobs) : 11 ≤ j.val := by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hj
      change 11 ≤ 12 + q.1.val
      omega
    have hScratch : 11 ≤ L.scratch.val := by change 11 ≤ 21; decide
    have hScratchOff : L.scratch ∉ observableReadoutWires jobs := by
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
    have hSupport : observableReadoutClean jobs y ↔ observableReadoutClean (jobs ++ [p]) x := by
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
    have hPrefix : y ∘ cvqcPrivate4_dataPrefix = x ∘ cvqcPrivate4_dataPrefix := by
      funext j
      apply Function.update_of_ne
      intro h
      have he := congrArg Fin.val h
      change j.val = read.val at he
      have hJ := j.isLt
      omega
    have hPrev : observableReadoutProduct jobs y = observableReadoutProduct jobs x := by
      apply cvqcPrivate4_readoutProduct_same y x
      intro j hj
      apply Function.update_of_ne
      rintro rfl
      exact hNot hj
    have hCircuit : observableReadouts (jobs ++ [p]) = observableReadouts jobs ++ wordMeasurement L w := by
      simp [observableReadouts, cvqcPrivate4_operation, L, w]
    have hAppend (a b : Layered secondBodyWidth) (χ : QState secondBodyWidth) :
        runLayered (a ++ b) χ = runLayered b (runLayered a χ) := List.foldl_append ..
    rw [hCircuit, hAppend]
    change runLayered (wordMeasurement L w) φ x = _
    have hProduct : observableReadoutProduct (jobs ++ [p]) x =
        observableProjector p.2 (x read) * observableReadoutProduct jobs x := by
      simp only [observableReadoutProduct, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    by_cases hs : x L.scratch = true
    · rw [wordMeasurement_clean L w φ hScratchZero x hs]
      have hOff : L.scratch ∉ observableReadoutWires (jobs ++ [p]) := by
        rw [hWritten, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hScratchOff, secondLayout.scratchOffReport p.1⟩
      have hFalse : ¬observableReadoutClean (jobs ++ [p]) x := by
        intro h
        exact Bool.noConfusion ((h L.scratch hScratch hOff).symm.trans hs)
      rw [if_neg hFalse]
    · have hs₀ := Bool.eq_false_of_not_eq_true hs
      have hProbe := wordMeasurement_run L w φ hCtrlZero x hs₀
      dsimp only at hProbe
      rw [hProbe, ← embedRun_update L.data w L.control L.controlOffData φ x false]
      have hAct : runLayer (w.map (Steane.embedInstr L.data)) φ y =
          if observableReadoutClean jobs y then
            (observableMatrix p.2 *ᵥ (observableReadoutProduct jobs y *ᵥ ψ)) (y ∘ cvqcPrivate4_dataPrefix)
          else 0 := by
        let work := L.data conjugationScratch
        have hWork : 11 ≤ work.val := by change 11 ≤ 11; decide
        have hWorkOff : work ∉ observableReadoutWires jobs := by
          rintro h
          obtain ⟨r, _, hr⟩ := List.mem_map.mp h
          exact secondLayout.reportOffData r.1 conjugationScratch hr
        have hInner (u : Qubits secondBodyWidth) (hu : u work = true) : φ u = 0 := by
          rw [show φ u = _ from ih hOld u, if_neg]
          intro hu'
          exact Bool.noConfusion ((hu' work hWork hWorkOff).symm.trans hu)
        have hNative := placedObservable_run L.data p.2 φ hInner y
        change runLayer (w.map (Steane.embedInstr L.data)) φ y =
          if y work then 0 else (observableMatrix p.2 *ᵥ (fun a => φ (Steane.replaceBits cvqcPrivate4_dataPrefix y a)))
            (y ∘ cvqcPrivate4_dataPrefix) at hNative
        rw [hNative]
        have hKeep (u : Qubits 11) : observableReadoutClean jobs (Steane.replaceBits cvqcPrivate4_dataPrefix y u) ↔
            observableReadoutClean jobs y :=
          ⟨fun h j hj hm => (cvqcPrivate4_replace_active_work y u j hj).symm.trans (h j hj hm),
            fun h j hj hm => (cvqcPrivate4_replace_active_work y u j hj).trans (h j hj hm)⟩
        by_cases hClean : observableReadoutClean jobs y
        · have hW : y work = false := hClean work hWork hWorkOff
          have hF (u : Qubits 11) :
              φ (Steane.replaceBits cvqcPrivate4_dataPrefix y u) = (observableReadoutProduct jobs y *ᵥ ψ) u := by
            rw [show φ (Steane.replaceBits cvqcPrivate4_dataPrefix y u) = _ from ih hOld _,
              if_pos ((hKeep u).mpr hClean)]
            have hProd := cvqcPrivate4_readoutProduct_same (Steane.replaceBits cvqcPrivate4_dataPrefix y u) y
              (fun j hj => cvqcPrivate4_replace_active_work y u j (hWrittenHigh j hj))
            rw [hProd]
            have hData : Steane.replaceBits cvqcPrivate4_dataPrefix y u ∘ cvqcPrivate4_dataPrefix = u :=
              funext (Steane.replaceBits_inside cvqcPrivate4_dataPrefix y u)
            rw [hData]
          simp only [hW, Bool.false_eq_true, if_false, if_pos hClean]
          simp_rw [hF]
        · have hF : (fun u => φ (Steane.replaceBits cvqcPrivate4_dataPrefix y u)) = 0 := by
            funext u
            rw [show φ (Steane.replaceBits cvqcPrivate4_dataPrefix y u) = _ from ih hOld _,
              if_neg (fun h => hClean ((hKeep u).mp h))]
            rfl
          rw [if_neg hClean, hF, Matrix.mulVec_zero]
          split <;> rfl
      change (φ y + answerSign (x read) * runLayer (w.map (Steane.embedInstr L.data)) φ y) / 2 = _
      rw [hAct, show φ y = _ from ih hOld y, hProduct]
      by_cases hClean : observableReadoutClean jobs y
      · simp only [if_pos hClean, if_pos (hSupport.mp hClean)]
        rw [hPrev, hPrefix]
        rw [Matrix.mulVec_mulVec, observableProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
          Matrix.smul_mul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [if_neg hClean, if_neg (fun h => hClean (hSupport.mpr h)), mul_zero, add_zero, zero_div]


/-- The literal joint question orders the native probes exactly as its list. -/
def jointObservableJobs (qs : List (Observable 9)) (h : qs.length ≤ 9) : List ObservableJob :=
  (List.finRange qs.length).map fun i => (Fin.castLEEmb h i, qs.get i)

theorem jointObservable_readouts (qs : List (Observable 9)) (h : qs.length ≤ 9) :
    questionCircuit secondLayout (.joint qs) h = observableReadouts (jointObservableJobs qs h) := by
  simp only [questionCircuit, jointCircuit, observableReadouts, jointObservableJobs, cvqcPrivate4_operation, List.flatMap_map]

theorem jointObservable_nodup (qs : List (Observable 9)) (h : qs.length ≤ 9) :
    (observableReadoutWires (jointObservableJobs qs h)).Nodup := by
  simp only [observableReadoutWires, jointObservableJobs, List.map_map, Function.comp_def]
  exact (List.nodup_finRange _).map (((Fin.castLEEmb h).trans cvqcPrivate4_writeBank).injective)

theorem jointObservable_matrix (qs : List (Observable 9)) (h : qs.length ≤ 9)
    (x : Qubits secondBodyWidth) (i : Qubits 11) :
    let jobs := jointObservableJobs qs h
    nativeSeedMatrix (by decide : 11 ≤ secondBodyWidth) (questionCircuit secondLayout (.joint qs) h) x i =
      if observableReadoutClean jobs x then observableReadoutProduct jobs x (x ∘ cvqcPrivate4_dataPrefix) i else 0 := by
  dsimp only
  rw [jointObservable_readouts, nativeSeedMatrix_apply, observableReadouts_run _ (jointObservable_nodup qs h),
    Matrix.mulVec_single_one]
  rfl

theorem smallObservable_matrix (q : Observable 9) (h : (Question.small q).answerBits ≤ 9)
    (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix (by decide : 11 ≤ secondBodyWidth) (questionCircuit secondLayout (.small q) h) x i =
      if observableReadoutClean [(0, q)] x then
        observableProjector q (x (secondLayout.report 0)) (x ∘ cvqcPrivate4_dataPrefix) i else 0 := by
  have hCircuit : questionCircuit secondLayout (.small q) h = observableReadouts [(0, q)] := by
    simp [questionCircuit, jointCircuit, observableReadouts, cvqcPrivate4_operation, List.finRange_succ, List.finRange_zero]
  have hW : (observableReadoutWires [(0, q)]).Nodup := List.nodup_singleton _
  rw [hCircuit, nativeSeedMatrix_apply, observableReadouts_run _ hW]
  simp only [observableReadoutProduct, List.foldl_cons, List.foldl_nil, Matrix.mul_one, Matrix.mulVec_single_one]
  rfl

theorem threeObservable_matrix (p q r : Observable 9) (h : (Question.joint [p, q, r]).answerBits ≤ 9)
    (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix (by decide : 11 ≤ secondBodyWidth) (questionCircuit secondLayout (.joint [p, q, r]) h) x i =
      if observableReadoutClean [(0, p), (1, q), (2, r)] x then
        (observableProjector r (x (secondLayout.report 2)) *
          (observableProjector q (x (secondLayout.report 1)) * observableProjector p (x (secondLayout.report 0))))
          (x ∘ cvqcPrivate4_dataPrefix) i else 0 := by
  have hJ : jointObservableJobs [p, q, r] h = [(0, p), (1, q), (2, r)] := rfl
  have hP := jointObservable_matrix [p, q, r] h x i
  rw [hJ] at hP
  simpa only [observableReadoutProduct, List.foldl_cons, List.foldl_nil, Matrix.mul_one] using hP

theorem twoObservable_matrix (p q : Observable 9) (h : (Question.joint [p, q]).answerBits ≤ 9)
    (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix (by decide : 11 ≤ secondBodyWidth) (questionCircuit secondLayout (.joint [p, q]) h) x i =
      if observableReadoutClean [(0, p), (1, q)] x then
        (observableProjector q (x (secondLayout.report 1)) * observableProjector p (x (secondLayout.report 0)))
          (x ∘ cvqcPrivate4_dataPrefix) i else 0 := by
  have hJ : jointObservableJobs [p, q] h = [(0, p), (1, q)] := rfl
  have hP := jointObservable_matrix [p, q] h x i
  rw [hJ] at hP
  simpa only [observableReadoutProduct, List.foldl_cons, List.foldl_nil, Matrix.mul_one] using hP

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalReadout


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram NativeProgramEncoding

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

private theorem cvqcPrivate5_firstStep_run_initial (d : RoundBounds) (packet : Str) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) =
      runLayered (Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A)) (d.initialState A packet) := by
  dsimp only
  let A := M.toTM2ComputableAux
  rw [d.firstStep_run A packet (zeroState (d.width A))]
  have hAppend (a b : Layered (d.width A)) (v : QState (d.width A)) :
      runLayered (a ++ b) v = runLayered b (runLayered a v) := List.foldl_append ..
  simp only [RoundBounds.initialState, RoundBounds.prepare, hAppend, fixedReportCircuit_run]
  rfl

/-- Every live output configuration of the first response belongs to the
installed Eval program and has clean interpreter workspace. -/
theorem firstStep_installed (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit)
    (x : Qubits (d.width M.toTM2ComputableAux)) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x ≠ 0 →
      installed (d.pipeline.layout A) (evalWord E hFit) (evalRoute d.pipeline.reports E hFit) (x ∘ d.evalBank A) := by
  classical
  let A := M.toTM2ComputableAux
  let L := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let ψ := fun z => d.initialState A packet (Steane.replaceBits (d.evalBank A) x z)
  let ξ := runLayered (W.preparation d.pipeline.fits p) ψ
  obtain ⟨_, _, hPrep, _⟩ := firstStep_eval_amplitude M d packet hPacket hTime hCap E hFit hG hRaw
  dsimp only
  intro hx
  rw [cvqcPrivate5_firstStep_run_initial M d packet, Steane.runEmbedded_apply] at hx
  have hf : runLayered (d.pipeline.circuit A) ψ = runLayered (circuit L) ξ := by
    simp only [PipelineBounds.circuit, CompilerWires.circuit, CompilerWires.preparation, ξ, runLayered,
      List.foldl_append]
    rfl
  change runLayered (d.pipeline.circuit A) ψ (x ∘ d.evalBank A) ≠ 0 at hx
  rw [hf] at hx
  refine circuit_installed ξ (fun z hz => ?_) (x ∘ d.evalBank A) hx
  have h := hPrep x z hz
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A live report is the original Eval output bits in their original order,
followed by zeros up to the fixed public report length. -/
theorem firstStep_report (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit)
    (x : Qubits (d.width M.toTM2ComputableAux)) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    let e := (Fin.castLEEmb hFit).trans ((dataWire (d.pipeline.layout A)).trans (d.evalBank A))
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x ≠ 0 →
      P.outW.map x = List.ofFn (fun s : Fin d.pipeline.reports => ((E.outW[s.val]?).map (x ∘ e)).getD false) := by
  classical
  let A := M.toTM2ComputableAux
  let L := d.pipeline.layout A
  let e := (Fin.castLEEmb hFit).trans (dataWire L)
  let y := x ∘ d.evalBank A
  dsimp only
  intro hx
  have ready := firstStep_installed M d packet hPacket hTime hCap E hFit hG hRaw x hx
  obtain ⟨_, _, _, hAmp⟩ := firstStep_eval_amplitude M d packet hPacket hTime hCap E hFit hG hRaw
  have hRun := hAmp x ready.1 ready.2.1 ready.2.2.1 ready.2.2.2
  have hBits : y ∘ reportWire L = fun s => ((E.outW[s.val]?).map (y ∘ e)).getD false := by
    by_contra h
    have h' : ¬ ((x ∘ d.evalBank M.toTM2ComputableAux) ∘ reportWire (d.pipeline.layout M.toTM2ComputableAux) =
        fun s => ((E.outW[s.val]?).map ((x ∘ d.evalBank M.toTM2ComputableAux) ∘
          ((Fin.castLEEmb hFit).trans (dataWire (d.pipeline.layout M.toTM2ComputableAux))))).getD false) := h
    rw [if_neg h'] at hRun
    exact hx hRun
  change (List.ofFn (d.reportWires A)).map x = _
  rw [List.map_ofFn]
  exact congrArg List.ofFn hBits

/-- The undersized fallback produces the fixed all-zero ciphertext report on
every live branch of the concrete source step. -/
theorem firstStep_dummyReport (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (hRaw : f (d.headerCode ++ packet) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports dummyEval (Nat.zero_le _))
    (x : Qubits (d.width M.toTM2ComputableAux)) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x ≠ 0 →
      P.outW.map x = List.replicate d.pipeline.reports false := by
  dsimp only
  intro hx
  rw [firstStep_report M d packet hPacket hTime hCap dummyEval (Nat.zero_le _) (Nat.zero_le _) hRaw x hx]
  simp

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestJointParityConsistency


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate6_dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

theorem eprOutput_selected {I A B : Type*} [Fintype I]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) (x : A) (y : B) (i j : I)
    (P Q : Matrix I I ℂ) (hX hY : Prop) [Decidable hX] [Decidable hY]
    (hU : ∀ k, U x k = if hX then P i k else 0)
    (hV : ∀ k, V y k = if hY then Q j k else 0) :
    eprOutput c U V y x = if hX ∧ hY then c * (Q * Pᴴ) j i else 0 := by
  rw [eprOutput_apply]
  simp_rw [hU, hV]
  by_cases hx : hX
  · by_cases hy : hY
    · rw [if_pos ⟨hx, hy⟩, Matrix.mul_apply]
      congr 1
      simp only [if_pos hx, if_pos hy, Matrix.conjTranspose_apply]
    · rw [if_neg (fun h => hy h.2)]
      simp only [if_neg hy, zero_mul, Finset.sum_const_zero, mul_zero]
  · rw [if_neg (fun h => hx h.1)]
    simp only [if_neg hx, star_zero, mul_zero, Finset.sum_const_zero]

private abbrev cvqcPrivate6_jointJobs (p q : ParityLabel 9) : List ParityJob := [(0, p), (1, q)]

private def cvqcPrivate6_jointQuestion (p q : ParityLabel 9) : Question 9 :=
  .joint [parityLabel p.1 p.2, parityLabel q.1 q.2]

private def cvqcPrivate6_parityAt (p : ParityLabel 9) (i : Fin 9) (x : Qubits secondBodyWidth) :=
  parityProjector p.1 p.2 (x (secondLayout.report i))

private theorem cvqcPrivate6_joint_projectors_orthogonal (p q : ParityLabel 9) (x y : Qubits secondBodyWidth)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2)
    (h : x (secondLayout.report 0) ≠ y (secondLayout.report 0) ∨
      x (secondLayout.report 1) ≠ y (secondLayout.report 1)) :
    (cvqcPrivate6_parityAt q 1 y * cvqcPrivate6_parityAt p 0 y) * (cvqcPrivate6_parityAt p 0 x * cvqcPrivate6_parityAt q 1 x) = 0 := by
  have hSwap₀ : cvqcPrivate6_parityAt q 1 y * cvqcPrivate6_parityAt p 0 y = cvqcPrivate6_parityAt p 0 y * cvqcPrivate6_parityAt q 1 y :=
    (parityProjectors_commute p q _ _ hComm).symm
  have hSwap₁ : cvqcPrivate6_parityAt q 1 y * cvqcPrivate6_parityAt p 0 x = cvqcPrivate6_parityAt p 0 x * cvqcPrivate6_parityAt q 1 y :=
    (parityProjectors_commute p q _ _ hComm).symm
  have hProd : (cvqcPrivate6_parityAt q 1 y * cvqcPrivate6_parityAt p 0 y) * (cvqcPrivate6_parityAt p 0 x * cvqcPrivate6_parityAt q 1 x) =
      (cvqcPrivate6_parityAt p 0 y * cvqcPrivate6_parityAt p 0 x) * (cvqcPrivate6_parityAt q 1 y * cvqcPrivate6_parityAt q 1 x) := by
    calc
      _ = cvqcPrivate6_parityAt p 0 y * ((cvqcPrivate6_parityAt q 1 y * cvqcPrivate6_parityAt p 0 x) * cvqcPrivate6_parityAt q 1 x) := by
        rw [hSwap₀, Matrix.mul_assoc, Matrix.mul_assoc (cvqcPrivate6_parityAt q 1 y)]
      _ = _ := by
        rw [hSwap₁]
        simp only [Matrix.mul_assoc]
  rw [hProd]
  rcases h with hl | hr
  · have hZero : cvqcPrivate6_parityAt p 0 y * cvqcPrivate6_parityAt p 0 x = 0 := parityProjector_orthogonal p.1 p.2 _ _ hl.symm
    rw [hZero, Matrix.zero_mul]
  · have hZero : cvqcPrivate6_parityAt q 1 y * cvqcPrivate6_parityAt q 1 x = 0 := parityProjector_orthogonal q.1 q.2 _ _ hr.symm
    rw [hZero, Matrix.mul_zero]

private theorem cvqcPrivate6_joint_same_zero (p q : ParityLabel 9) (c : ℂ) (x y : Qubits secondBodyWidth)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2)
    (h : x (secondLayout.report 0) ≠ y (secondLayout.report 0) ∨
        x (secondLayout.report 1) ≠ y (secondLayout.report 1)) :
    let U := nativeSeedMatrix basisBodyFit (parityReadouts (cvqcPrivate6_jointJobs p q))
    eprOutput c U U y x = 0 := by
  dsimp only
  rw [eprOutput_selected c _ _ x y (x ∘ cvqcPrivate6_dataPrefix) (y ∘ cvqcPrivate6_dataPrefix)
    (cvqcPrivate6_parityAt q 1 x * cvqcPrivate6_parityAt p 0 x) (cvqcPrivate6_parityAt q 1 y * cvqcPrivate6_parityAt p 0 y)
    (parityReadoutClean (cvqcPrivate6_jointJobs p q) x) (parityReadoutClean (cvqcPrivate6_jointJobs p q) y)
    (jointParity_matrix p q x) (jointParity_matrix p q y)]
  have hP : (cvqcPrivate6_parityAt p 0 x)ᴴ = cvqcPrivate6_parityAt p 0 x := parityProjector_hermitian p.1 p.2 _
  have hQ : (cvqcPrivate6_parityAt q 1 x)ᴴ = cvqcPrivate6_parityAt q 1 x := parityProjector_hermitian q.1 q.2 _
  rw [Matrix.conjTranspose_mul, hP, hQ, cvqcPrivate6_joint_projectors_orthogonal p q x y hComm h, Matrix.zero_apply,
    mul_zero, ite_self]

private def cvqcPrivate6_sameJointTrial (p q : ParityLabel 9) : Trial 9 :=
  ⟨cvqcPrivate6_jointQuestion p q, cvqcPrivate6_jointQuestion p q, fun a b => a == b⟩

private theorem cvqcPrivate6_jointReportedBits (x : Qubits secondBodyWidth) :
    (bodyReport x).take 2 = [x (secondLayout.report 0), x (secondLayout.report 1)] := by
  change (List.ofFn (x ∘ secondLayout.report)).take 2 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.ofFn_succ, List.take_succ_cons, List.take_zero]
  rfl

private theorem cvqcPrivate6_joint_same_accept (p q : ParityLabel 9) (x y : Qubits secondBodyWidth)
    (ha : x (secondLayout.report 0) = y (secondLayout.report 0))
    (hb : x (secondLayout.report 1) = y (secondLayout.report 1)) :
    (cvqcPrivate6_sameJointTrial p q).acceptsReport (bodyReport x) (bodyReport y) = true := by
  change (cvqcPrivate6_sameJointTrial p q).accepts ((bodyReport x).take 2) ((bodyReport y).take 2) = true
  rw [cvqcPrivate6_jointReportedBits, cvqcPrivate6_jointReportedBits, ha, hb]
  simp [Trial.accepts, cvqcPrivate6_sameJointTrial, cvqcPrivate6_jointQuestion, Question.answerBits]

/-- The actual joint instruments for two commuting parity reflections
report the same two-bit outcome on either EPR half. -/
theorem idealSameJointParity_perfect (p q : ParityLabel 9) (h : (cvqcPrivate6_sameJointTrial p q).WithinFrame)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    idealSourceTrialScore (cvqcPrivate6_sameJointTrial p q) h = 1 := by
  let C := parityReadouts (cvqcPrivate6_jointJobs p q)
  let U := nativeSeedMatrix basisBodyFit C
  let t := cvqcPrivate6_sameJointTrial p q
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hFirst : questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1 = C := jointParity_readouts p q _
  have hSecond : questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1 = C := jointParity_readouts p q _
  unfold idealSourceTrialScore
  rw [hFirst, hSecond, ← nativePair_mass C C]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U U y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U U y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hm : x (secondLayout.report 0) ≠ y (secondLayout.report 0) ∨
        x (secondLayout.report 1) ≠ y (secondLayout.report 1) := by
      by_contra! h
      exact hAccept (cvqcPrivate6_joint_same_accept p q x y h.1 h.2)
    have hz : eprOutput c U U y x = 0 := cvqcPrivate6_joint_same_zero p q c x y hComm hm
    simp [hz]

private theorem cvqcPrivate6_joint_selected_zero (p q : ParityLabel 9) (s : Bool) (c : ℂ) (x y : Qubits secondBodyWidth)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2)
    (h : x (secondLayout.report (if s then 1 else 0)) ≠ y (secondLayout.report 0)) :
    let r := if s then q else p
    let U := nativeSeedMatrix basisBodyFit (parityReadouts (cvqcPrivate6_jointJobs p q))
    let V := nativeSeedMatrix basisBodyFit (wordMeasurement parityProbe (observableWord (parityLabel r.1 r.2)))
    eprOutput c U V y x = 0 := by
  dsimp only
  let r := if s then q else p
  rw [eprOutput_selected c _ _ x y (x ∘ cvqcPrivate6_dataPrefix) (y ∘ cvqcPrivate6_dataPrefix)
    (cvqcPrivate6_parityAt q 1 x * cvqcPrivate6_parityAt p 0 x) (cvqcPrivate6_parityAt r 0 y)
    (parityReadoutClean (cvqcPrivate6_jointJobs p q) x) (cleanParityReport y)
    (jointParity_matrix p q x) (parityProbe_seed_matrix r.1 r.2 y)]
  have hP : (cvqcPrivate6_parityAt p 0 x)ᴴ = cvqcPrivate6_parityAt p 0 x := parityProjector_hermitian p.1 p.2 _
  have hQ : (cvqcPrivate6_parityAt q 1 x)ᴴ = cvqcPrivate6_parityAt q 1 x := parityProjector_hermitian q.1 q.2 _
  rw [Matrix.conjTranspose_mul, hP, hQ]
  have hZero : cvqcPrivate6_parityAt r 0 y * (cvqcPrivate6_parityAt p 0 x * cvqcPrivate6_parityAt q 1 x) = 0 := by
    cases s
    · have he : cvqcPrivate6_parityAt p 0 y * cvqcPrivate6_parityAt p 0 x = 0 :=
        parityProjector_orthogonal p.1 p.2 _ _ h.symm
      change cvqcPrivate6_parityAt p 0 y * (cvqcPrivate6_parityAt p 0 x * cvqcPrivate6_parityAt q 1 x) = _
      rw [← Matrix.mul_assoc, he, Matrix.zero_mul]
    · have he : cvqcPrivate6_parityAt q 0 y * cvqcPrivate6_parityAt q 1 x = 0 :=
        parityProjector_orthogonal q.1 q.2 _ _ h.symm
      have hs : cvqcPrivate6_parityAt q 0 y * cvqcPrivate6_parityAt p 0 x = cvqcPrivate6_parityAt p 0 x * cvqcPrivate6_parityAt q 0 y :=
        (parityProjectors_commute p q _ _ hComm).symm
      change cvqcPrivate6_parityAt q 0 y * (cvqcPrivate6_parityAt p 0 x * cvqcPrivate6_parityAt q 1 x) = _
      rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, he, Matrix.mul_zero]
  rw [hZero, Matrix.zero_apply, mul_zero, ite_self]

private def cvqcPrivate6_commutationParityTrial (p q : ParityLabel 9) (s : Bool) : Trial 9 :=
  commutation (.parity p) (.parity q) s

private theorem cvqcPrivate6_commutationParity_accept (p q : ParityLabel 9) (s : Bool) (x y : Qubits secondBodyWidth)
    (h : x (secondLayout.report (if s then 1 else 0)) = y (secondLayout.report 0)) :
    (cvqcPrivate6_commutationParityTrial p q s).acceptsReport (bodyReport x) (bodyReport y) = true := by
  have hY : (bodyReport y).take 1 = [y (secondLayout.report 0)] := by
    change (List.ofFn (y ∘ secondLayout.report)).take 1 = _
    rw [List.ofFn_succ, List.take_succ_cons, List.take_zero]
    rfl
  change (cvqcPrivate6_commutationParityTrial p q s).accepts ((bodyReport x).take 2) ((bodyReport y).take 1) = true
  rw [cvqcPrivate6_jointReportedBits, hY]
  cases s
  · change (x (secondLayout.report 0) == y (secondLayout.report 0)) = true
    exact beq_iff_eq.mpr h
  · change (x (secondLayout.report 1) == y (secondLayout.report 0)) = true
    exact beq_iff_eq.mpr h

/-- The single selected parity agrees exactly with the corresponding
outcome of the other party's native commuting joint measurement. -/
theorem idealCommutationParity_perfect (p q : ParityLabel 9) (s : Bool)
    (h : (cvqcPrivate6_commutationParityTrial p q s).WithinFrame)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    idealSourceTrialScore (cvqcPrivate6_commutationParityTrial p q s) h = 1 := by
  let r := if s then q else p
  let t := cvqcPrivate6_commutationParityTrial p q s
  let C := parityReadouts (cvqcPrivate6_jointJobs p q)
  let D := wordMeasurement parityProbe (observableWord (parityLabel r.1 r.2))
  let U := nativeSeedMatrix basisBodyFit C
  let V := nativeSeedMatrix basisBodyFit D
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hFirst : questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1 = C := jointParity_readouts p q _
  have hSecond : questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1 = D := by
    cases s
    · exact probe_for_parity p.1 p.2 _
    · exact probe_for_parity q.1 q.2 _
  unfold idealSourceTrialScore
  rw [hFirst, hSecond, ← nativePair_mass C D]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U V y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U V y x = 0 :=
      cvqcPrivate6_joint_selected_zero p q s c x y hComm (fun he => hAccept (cvqcPrivate6_commutationParity_accept p q s x y he))
    simp [hz]

theorem idealCommutationParity_wrapper_perfect (p q : ParityLabel 9) (s consistent marginal : Bool)
    (h : (wrapConsistency (commutation (.parity p) (.parity q) s) consistent marginal).WithinFrame)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    idealSourceTrialScore (wrapConsistency (commutation (.parity p) (.parity q) s) consistent marginal) h = 1 := by
  cases consistent
  · exact idealCommutationParity_perfect p q s h hComm
  · cases marginal
    · exact idealSameJointParity_perfect p q h hComm
    · cases s
      · exact idealSameParity_perfect p.1 p.2 h
      · exact idealSameParity_perfect q.1 q.2 h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMixedNormalSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- One native difference-hiding budget for the source conjugation and
the extended-Pauli normal-form rewrites. -/
def groupProductGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  largeConjugationGateBudget B + mixedNormalGateBudget B

theorem mixedNormalGateBudget_le_groupProduct {n : ℕ} (B : RoundStep n) :
    mixedNormalGateBudget B ≤ groupProductGateBudget B := Nat.le_add_left _ _

theorem conjugationGateBudget_le_groupProduct {n : ℕ} (B : RoundStep n) :
    conjugationGateBudget B ≤ groupProductGateBudget B :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- Both mixed normal forms in Lemma 4.19, pointwise from the sampled score
and the literal native conjugation comparisons. -/
theorem mixedNormalForms_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a b : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    E (mixedGXNormalDefect B j a b) ≤ 85515776 * δ + 16623680 * η ∧
      E (mixedGYNormalDefect B j a b) ≤ 106694773760 * δ + 25722057616 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let e := coordinateMask j
  let C := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
  have hGX : E (mixedGXDefect B a b) ≤ 11487616 * δ + 2774864 * η := by
    have h := conjugationGX_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (Nat.le_add_right _ _)) hComb wire hOut q hFit a b
    have hu : mixedParityDifference a b = remainderMask a b := by
      funext i
      exact Bool.and_comm _ _
    have hv : mixedParityIntersection a b = overlapMask a b := by
      funext i
      exact Bool.and_comm _ _
    simpa only [mixedGXDefect, hu, hv, E, δ] using h
  have hYX : E C ≤ 68910784 * δ + 16644672 * η :=
    conjugationYX_FG_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (conjugationGateBudget_le_groupProduct B)) hComb wire hOut q hFit e
  have hx : E (mixedGXNormalDefect B j a b) ≤ 4 * E (mixedGXDefect B a b) + 39565312 * δ + 5524224 * η :=
    mixedGXNormal_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit j a b
  have hy : E (mixedGYNormalDefect B j a b) ≤
      32 * E (mixedGXDefect B a b) + 1536 * E C + 480205824 * δ + 67045776 * η :=
    mixedGYNormal_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit j a b
  exact ⟨by linarith only [hx, hGX], by linarith only [hy, hGX, hYX]⟩

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeMagicLine


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

abbrev SourceOperator := Matrix (Qubits 11) (Qubits 11) ℂ

/-- The two small observables tested by a Magic Square share an independent
auxiliary X/Z pair, and anticommute with one another. -/
structure MagicSquarePair (a b : Small 9) : Prop where
  squareA : observableMatrix (.small a) * observableMatrix (.small a) = 1
  squareB : observableMatrix (.small b) * observableMatrix (.small b) = 1
  commuteAX : Commute (observableMatrix (.small a)) (sourceAuxX squareFlag)
  commuteAZ : Commute (observableMatrix (.small a)) (sourceAuxZ squareFlag)
  commuteBX : Commute (observableMatrix (.small b)) (sourceAuxX squareFlag)
  commuteBZ : Commute (observableMatrix (.small b)) (sourceAuxZ squareFlag)
  anti : observableMatrix (.small b) * observableMatrix (.small a) =
    -(observableMatrix (.small a) * observableMatrix (.small b))

/-- A physical cell can be addressed either by its original small label or
by its Magic Square coordinates. -/
theorem observableMatrix_cell (a b : Small 9) (i j : Fin 3) :
    observableMatrix (cell a b i j) =
      squareOperators (observableMatrix (.small a)) (observableMatrix (.small b))
        (sourceAuxX squareFlag) (sourceAuxZ squareFlag) i j := by
  by_cases hA : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := hA
    rfl
  · by_cases hB : i = 1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hB
      rfl
    · rw [cell, if_neg hA, if_neg hB, observableMatrix_square]

def magicLineCell (a b : Small 9) (column : Bool) (line slot : Fin 3) : Observable 9 :=
  if column then cell a b slot line else cell a b line slot

private theorem cvqcPrivate8_magicLine_op (a b : Small 9) (column : Bool) (line slot : Fin 3) :
    observableMatrix (magicLineCell a b column line slot) =
      lineOperator (observableMatrix (.small a)) (observableMatrix (.small b))
        (sourceAuxX squareFlag) (sourceAuxZ squareFlag) column line slot := by
  cases column
  · exact observableMatrix_cell a b line slot
  · exact observableMatrix_cell a b slot line

theorem magicLine_square (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line slot : Fin 3) :
    observableMatrix (magicLineCell a b column line slot) *
      observableMatrix (magicLineCell a b column line slot) = 1 := by
  rw [cvqcPrivate8_magicLine_op, lineOperator]
  cases column
  · exact squareOperators_involutions _ _ _ _ h.commuteAX h.commuteAZ h.commuteBX h.commuteBZ h.anti
      (sourceAux_anticommute squareFlag) h.squareA h.squareB (sourceAuxX_square squareFlag) (sourceAuxZ_square squareFlag) line slot
  · exact squareOperators_involutions _ _ _ _ h.commuteAX h.commuteAZ h.commuteBX h.commuteBZ h.anti
      (sourceAux_anticommute squareFlag) h.squareA h.squareB (sourceAuxX_square squareFlag) (sourceAuxZ_square squareFlag) slot line

theorem observable_hermitian_of_square (q : Observable 9) (h : observableMatrix q * observableMatrix q = 1) :
    (observableMatrix q)ᴴ = observableMatrix q := by
  calc
    _ = (observableMatrix q)ᴴ * (observableMatrix q * observableMatrix q) := by rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, observableMatrix_unitary, Matrix.one_mul]

private theorem cvqcPrivate8_magicLine_commute (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line : Fin 3)
    (i j : Fin 3) : Commute (observableMatrix (magicLineCell a b column line i))
      (observableMatrix (magicLineCell a b column line j)) := by
  let A := observableMatrix (.small a)
  let B := observableMatrix (.small b)
  let X := sourceAuxX squareFlag
  let Z := sourceAuxZ squareFlag
  let M := lineOperator A B X Z column line
  rw [cvqcPrivate8_magicLine_op, cvqcPrivate8_magicLine_op]
  change Commute (M i) (M j)
  have h01 : Commute (M 0) (M 1) :=
    square_line_commute_first_two A B X Z h.commuteAX h.commuteAZ h.commuteBX h.commuteBZ h.anti
      (sourceAux_anticommute squareFlag) column line
  have hThird : M 1 * M 0 = if column && (line == 2) then -(M 2) else M 2 :=
    square_line_signed_third A B X Z h.anti column line
  have h02 : Commute (M 0) (M 2) := by
    have he := h01.mul_right (Commute.refl (M 0))
    by_cases hs : (column && (line == 2)) = true
    · rw [if_pos hs] at hThird
      rw [hThird] at he
      simpa only [neg_neg] using he.neg_right
    · rw [if_neg hs] at hThird
      rwa [hThird] at he
  have h12 : Commute (M 1) (M 2) := by
    have he := (Commute.refl (M 1)).mul_right h01.symm
    by_cases hs : (column && (line == 2)) = true
    · rw [if_pos hs] at hThird
      rw [hThird] at he
      simpa only [neg_neg] using he.neg_right
    · rw [if_neg hs] at hThird
      rwa [hThird] at he
  fin_cases i <;> fin_cases j <;>
    first | exact Commute.refl _ | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm

private theorem cvqcPrivate8_magicLine_product (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line : Fin 3) :
    let M i := observableMatrix (magicLineCell a b column line i)
    M 2 * (M 1 * M 0) = answerSign (column && (line == 2)) • (1 : SourceOperator) := by
  dsimp only
  simp only [cvqcPrivate8_magicLine_op]
  rw [square_line_product _ _ _ _ h.commuteAX h.commuteAZ h.commuteBX h.commuteBZ h.anti
    (sourceAux_anticommute squareFlag) h.squareA h.squareB (sourceAuxX_square squareFlag) (sourceAuxZ_square squareFlag)]
  cases (column && (line == 2)) <;> simp [answerSign]

theorem observableProjector_hermitian (q : Observable 9) (a : Bool)
    (h : observableMatrix q * observableMatrix q = 1) : (observableProjector q a)ᴴ = observableProjector q a := by
  cases a <;> simp [observableProjector, answerSign, Matrix.conjTranspose_smul, observable_hermitian_of_square q h]

theorem observableProjector_eigen (q : Observable 9) (a : Bool)
    (h : observableMatrix q * observableMatrix q = 1) :
    observableMatrix q * observableProjector q a = answerSign a • observableProjector q a := by
  cases a
  · simp only [observableProjector, answerSign, Bool.false_eq_true, if_false, one_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, h, add_comm]
  · simp only [observableProjector, answerSign, if_true, neg_one_smul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_neg, h]
    module

theorem observable_commute_projector (p q : Observable 9) (a : Bool)
    (h : Commute (observableMatrix p) (observableMatrix q)) :
    Commute (observableMatrix p) (observableProjector q a) := by
  show observableMatrix p * observableProjector q a = observableProjector q a * observableMatrix p
  simp only [observableProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, h.eq]

theorem observableProjectors_commute (p q : Observable 9) (a b : Bool)
    (h : Commute (observableMatrix p) (observableMatrix q)) :
    Commute (observableProjector p a) (observableProjector q b) := by
  let Q := observableProjector q b
  have he : observableMatrix p * Q = Q * observableMatrix p := (observable_commute_projector p q b h).eq
  show observableProjector p a * Q = Q * observableProjector p a
  change ((2 : ℂ)⁻¹ • (1 + answerSign a • observableMatrix p)) * Q =
    Q * ((2 : ℂ)⁻¹ • (1 + answerSign a • observableMatrix p))
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, he]

/-- The three ordered physical projections for one line and one outcome. -/
def magicLineProjector (a b : Small 9) (column : Bool) (line : Fin 3) (s : Qubits 3) : SourceOperator :=
  observableProjector (magicLineCell a b column line 2) (s 2) *
    (observableProjector (magicLineCell a b column line 1) (s 1) *
      observableProjector (magicLineCell a b column line 0) (s 0))

theorem magicLineProjector_hermitian (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line : Fin 3)
    (s : Qubits 3) : (magicLineProjector a b column line s)ᴴ = magicLineProjector a b column line s := by
  let q i := magicLineCell a b column line i
  let P i := observableProjector (q i) (s i)
  change (P 2 * (P 1 * P 0))ᴴ = P 2 * (P 1 * P 0)
  have he (i : Fin 3) : (P i)ᴴ = P i := observableProjector_hermitian (q i) (s i) (magicLine_square a b h column line i)
  have hComm (i j : Fin 3) : P i * P j = P j * P i :=
    (observableProjectors_commute (q i) (q j) (s i) (s j) (cvqcPrivate8_magicLine_commute a b h column line i j)).eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, he, he, he, hComm 0 1]
  calc
    _ = P 1 * (P 0 * P 2) := Matrix.mul_assoc _ _ _
    _ = P 1 * (P 2 * P 0) := by rw [hComm 0 2]
    _ = _ := by rw [← Matrix.mul_assoc, hComm 1 2, Matrix.mul_assoc]

theorem magicLineProjector_eigen (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line slot : Fin 3)
    (s : Qubits 3) :
    observableMatrix (magicLineCell a b column line slot) * magicLineProjector a b column line s =
      answerSign (s slot) • magicLineProjector a b column line s := by
  let q i := magicLineCell a b column line i
  let M i := observableMatrix (q i)
  let P i := observableProjector (q i) (s i)
  change M slot * (P 2 * (P 1 * P 0)) = answerSign (s slot) • (P 2 * (P 1 * P 0))
  have ht (i : Fin 3) : M i * P i = answerSign (s i) • P i :=
    observableProjector_eigen (q i) (s i) (magicLine_square a b h column line i)
  have hs (i j : Fin 3) : M i * P j = P j * M i :=
    (observable_commute_projector (q i) (q j) (s j) (cvqcPrivate8_magicLine_commute a b h column line i j)).eq
  fin_cases slot
  · change M 0 * (P 2 * (P 1 * P 0)) = answerSign (s 0) • (P 2 * (P 1 * P 0))
    rw [← Matrix.mul_assoc, hs 0 2, Matrix.mul_assoc, ← Matrix.mul_assoc (M 0), hs 0 1,
      Matrix.mul_assoc (P 1), ht 0, Matrix.mul_smul, Matrix.mul_smul]
  · change M 1 * (P 2 * (P 1 * P 0)) = answerSign (s 1) • (P 2 * (P 1 * P 0))
    rw [← Matrix.mul_assoc, hs 1 2, Matrix.mul_assoc, ← Matrix.mul_assoc (M 1), ht 1,
      Matrix.smul_mul, Matrix.mul_smul]
  · change M 2 * (P 2 * (P 1 * P 0)) = answerSign (s 2) • (P 2 * (P 1 * P 0))
    rw [← Matrix.mul_assoc, ht 2, Matrix.smul_mul]

theorem answerSign_injective : Function.Injective answerSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [answerSign] at h

theorem adjoint_eigen (M J : SourceOperator) (s : Bool)
    (hM : Mᴴ = M) (hJ : Jᴴ = J) (hEigen : M * J = answerSign s • J) :
    J * M = answerSign s • J := by
  have he := congrArg Matrix.conjTranspose hEigen
  change (M * J)ᴴ = (answerSign s • J)ᴴ at he
  have hs : star (answerSign s) = answerSign s := by cases s <;> simp [answerSign]
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hM, hJ, hs] at he

theorem matrix_eigen_conflict (M A B : SourceOperator) (s t : Bool)
    (hA : A * M = answerSign s • A) (hB : M * B = answerSign t • B) (h : s ≠ t) :
    A * B = 0 := by
  have he : answerSign s • (A * B) = answerSign t • (A * B) := by
    calc
      _ = (A * M) * B := by rw [hA, Matrix.smul_mul]
      _ = A * (M * B) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [hB, Matrix.mul_smul]
  have hn : answerSign s - answerSign t ≠ 0 := sub_ne_zero.mpr (fun he => h (answerSign_injective he))
  exact (smul_eq_zero.mp (show (answerSign s - answerSign t) • (A * B) = 0 by
    rw [sub_smul, he, sub_self])).resolve_left hn

theorem observableProjector_conflicting (q : Observable 9) (a b : Bool)
    (hSq : observableMatrix q * observableMatrix q = 1) (h : a ≠ b) :
    observableProjector q a * observableProjector q b = 0 :=
  matrix_eigen_conflict (observableMatrix q) _ _ a b
    (adjoint_eigen _ _ a (observable_hermitian_of_square q hSq)
      (observableProjector_hermitian q a hSq) (observableProjector_eigen q a hSq))
    (observableProjector_eigen q b hSq) h

theorem magicLineProjector_conflicting (a b : Small 9) (h : MagicSquarePair a b) (column : Bool)
    (line : Fin 3) (s t : Qubits 3) (slot : Fin 3) (hDiff : s slot ≠ t slot) :
    magicLineProjector a b column line s * magicLineProjector a b column line t = 0 :=
  matrix_eigen_conflict (observableMatrix (magicLineCell a b column line slot)) _ _ (s slot) (t slot)
    (adjoint_eigen _ _ (s slot)
      (observable_hermitian_of_square _ (magicLine_square a b h column line slot))
      (magicLineProjector_hermitian a b h column line s) (magicLineProjector_eigen a b h column line slot s))
    (magicLineProjector_eigen a b h column line slot t) hDiff

/-- A report with the wrong signed product has zero live amplitude. -/
theorem magicLineProjector_wrong_parity (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line : Fin 3)
    (s : Qubits 3) (hn : xor (xor (s 0) (s 1)) (s 2) ≠ (column && (line == 2))) :
    magicLineProjector a b column line s = 0 := by
  let M i := observableMatrix (magicLineCell a b column line i)
  let J := magicLineProjector a b column line s
  have hE (i : Fin 3) : M i * J = answerSign (s i) • J := magicLineProjector_eigen a b h column line i s
  have hCmp : answerSign (column && (line == 2)) • J = answerSign (xor (xor (s 0) (s 1)) (s 2)) • J := by
    calc
      _ = (M 2 * (M 1 * M 0)) * J := by rw [cvqcPrivate8_magicLine_product a b h column line, Matrix.smul_mul, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc (M 1), hE 0, Matrix.mul_smul, hE 1, Matrix.mul_smul,
          Matrix.mul_smul, hE 2, smul_smul, smul_smul, answerSign_xor, answerSign_xor]
  have hd : answerSign (column && (line == 2)) - answerSign (xor (xor (s 0) (s 1)) (s 2)) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hn (answerSign_injective he).symm)
  exact (smul_eq_zero.mp (show (answerSign (column && (line == 2)) -
      answerSign (xor (xor (s 0) (s 1)) (s 2))) • J = 0 by rw [sub_smul, hCmp, sub_self])).resolve_left hd

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNOddFSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The product of F generators on the selected coordinates has normal
form `ω^|a| G(a) Z(a)` in the extended Pauli group. -/
def _root_.QSampVerif.ExtendedPauli.fWord {k : ℕ} (a : Qubits k) : ExtendedPauli k :=
  ⟨(hammingWeight a : ZMod 4), fun i => ⟨false, a i, a i⟩⟩

theorem compiledPauliMatrix_fWord {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :
    compiledPauliMatrix B j (ExtendedPauli.fWord a) =
      answerSign (productSign a) • ((if dotBits a a then pauliPhaseOperator B j else 1) *
        pauliBasisMatrix B G a * pauliBasisMatrix B Z a) := by
  obtain ⟨hLow, hHigh⟩ := weight_phase_bits a
  simp only [compiledPauliMatrix, pauliPhasePower, pauliNormalMatrix, ExtendedPauli.fWord, hLow, hHigh,
    pauliBasisMatrix_zero, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- With the alternate phase, the exact two-term odd F identity uses the
signed Z/G interchange and the even GZ/F relation. -/
theorem alternateOddF_normalForm_expansion {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9)
    (hOdd : dotBits a a = true) :
    let e := coordinateMask j
    let b := flipCoordinate a j
    let g := pauliBasisMatrix B G
    let f := pauliBasisMatrix B F
    let z := pauliBasisMatrix B Z
    let s := answerSign (productSign a)
    let t := answerSign (productSign b)
    let c := answerSign (dotBits e b)
    s • (alternatePhaseMaskMatrix B e * g a * z a) - f a =
      f e * (s • ((z e * g b - c • (g b * z e)) * z a) + t • (g b * z b - t • f b)) := by
  dsimp only
  change answerSign (productSign a) •
    (pauliBasisMatrix B F (coordinateMask j) * pauliBasisMatrix B Z (coordinateMask j) *
      pauliBasisMatrix B G (coordinateMask j) * pauliBasisMatrix B G a * pauliBasisMatrix B Z a) -
        pauliBasisMatrix B F a = _
  have hs : answerSign (productSign (flipCoordinate a j)) =
      answerSign (productSign a) * answerSign (dotBits (coordinateMask j) (flipCoordinate a j)) := by
    rw [productSign_flipCoordinate_of_odd a j hOdd, answerSign_xor]
  have ht : answerSign (productSign (flipCoordinate a j)) *
      answerSign (productSign (flipCoordinate a j)) = 1 := by
    cases productSign (flipCoordinate a j) <;> simp [answerSign]
  have hf : pauliBasisMatrix B F a =
      pauliBasisMatrix B F (coordinateMask j) * pauliBasisMatrix B F (flipCoordinate a j) := by
    rw [pauliBasisMatrix_anchor_flip]
    congr 1
    funext i
    unfold flipCoordinate
    cases a i <;> cases coordinateMask j i <;> rfl
  conv_lhs => rw [hf]
  simp only [Matrix.mul_assoc, pauliBasisMatrix_anchor_flip, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, ← hs, ht, one_smul]
  abel

theorem alternateOddF_normalForm_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) (hOdd : dotBits a a = true) :
    sourceQuestionError S κ L first prep q
      (answerSign (productSign a) • (alternatePhaseMaskMatrix B (coordinateMask j) *
        pauliBasisMatrix B G a * pauliBasisMatrix B Z a) - pauliBasisMatrix B F a) ≤
      169888 * sourceLocalLoss bits ε η + 23712 * η := by
  let e := coordinateMask j
  let b := flipCoordinate a j
  let g := pauliBasisMatrix (k := 9) B G
  let f := pauliBasisMatrix (k := 9) B F
  let z := pauliBasisMatrix (k := 9) B Z
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let D := z e * g b - answerSign (dotBits e b) • (g b * z e)
  let V := g b * z b - answerSign (productSign b) • f b
  have hD : E D ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit true 0 2 (by decide) e b
  have hV : E V ≤ 48 * δ + 4 * η :=
    evenProduct_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit true b (flipCoordinate_even_of_odd a j hOdd)
  have hIns : E (D * z a) ≤ 2 * E D + 32 * δ + 12 * η :=
    largeParity_product_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (phaseGateBudget_le_transfer B)) wire hOut q hFit Z G e b a (dotBits e b) true 0
  have hAdd := sourceQuestionError_add_le S κ L first prep q
    (answerSign (productSign a) • (D * z a)) (answerSign (productSign b) • V)
  dsimp only at hAdd
  rw [sourceQuestionError_sign, sourceQuestionError_sign] at hAdd
  rw [alternateOddF_normalForm_expansion B j a hOdd,
    sourceQuestionError_left_iso S κ L first prep q _ _ (pauliBasisMatrix_isometry B F e)]
  change E (answerSign (productSign a) • (D * z a) + answerSign (productSign b) • V) ≤ _
  change E (answerSign (productSign a) • (D * z a) + answerSign (productSign b) • V) ≤
    2 * E (D * z a) + 2 * E V at hAdd
  linarith

/-- Lemma 4.18 for the actual compiled F word. The only additional source
defect is the mixed YX/FG comparison at the fixed anchor mask. -/
theorem compiledPauliMatrix_fWord_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) :
    let e := coordinateMask j
    let E := sourceQuestionError S κ L first prep q
    let D := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
    E (compiledPauliMatrix B j (ExtendedPauli.fWord a) - pauliBasisMatrix B F a) ≤
      64 * E D + 3056640 * sourceLocalLoss bits ε η + 426760 * η := by
  let e := coordinateMask j
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let D := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
  let T := phaseMaskMatrix B e - alternatePhaseMaskMatrix B e
  let g := pauliBasisMatrix B G a
  let z := pauliBasisMatrix B Z a
  let f := pauliBasisMatrix B F a
  let s := answerSign (productSign a)
  change E (compiledPauliMatrix B j (ExtendedPauli.fWord a) - f) ≤ 64 * E D + 3056640 * δ + 426760 * η
  rw [compiledPauliMatrix_fWord]
  cases h : dotBits a a
  · let M := g * z - s • f
    have hM : E M ≤ 48 * δ + 4 * η :=
      evenProduct_error_of_score S κ L bits first B prep decode ε η hChsh hScore
        (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit true a h
    have hEq : s • (g * z) - f = s • M := by
      dsimp only [s, M]
      rw [smul_sub, smul_smul]
      cases productSign a <;> simp [answerSign]
    simp only [Bool.false_eq_true, if_false, Matrix.one_mul]
    change E (s • (g * z) - f) ≤ _
    rw [hEq, show E (s • M) = E M from sourceQuestionError_sign S κ L first prep q M (productSign a)]
    have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
    have hD : 0 ≤ E D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · simp only [if_true]
    let A := s • (alternatePhaseMaskMatrix B e * g * z) - f
    have hEq : s • (pauliPhaseOperator B j * g * z) - f = s • (T * g * z) + A := by
      rw [← phaseMaskMatrix_coordinate]
      simp only [T, A, Matrix.sub_mul, smul_sub]
      abel
    have hT : E T ≤ 8 * E D + 339584 * δ + 47408 * η :=
      phaseTransfer_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore hHide wire hOut q hFit e
    have hIns : E (T * g * z) ≤ 4 * E T + 96 * δ + 36 * η :=
      (phaseTransfer_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide wire hOut q hFit
        e a a true true 2 0).2
    have hA : E A ≤ 169888 * δ + 23712 * η :=
      alternateOddF_normalForm_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore
        hHide wire hOut q hFit j a h
    have hSum := sourceQuestionError_add_le S κ L first prep q (s • (T * g * z)) A
    dsimp only [s] at hSum
    rw [sourceQuestionError_sign] at hSum
    change E (s • (pauliPhaseOperator B j * g * z) - f) ≤ _
    rw [hEq]
    change E (s • (T * g * z) + A) ≤ 2 * E (T * g * z) + 2 * E A at hSum
    linarith

/-- The F estimate is uniform over all probability weights on masks. -/
theorem compiledPauliMatrix_fWord_average_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (μ : Qubits 9 → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) :
    let e := coordinateMask j
    let E := sourceQuestionError S κ L first prep q
    let D := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
    (∑ a, μ a * E (compiledPauliMatrix B j (ExtendedPauli.fWord a) - pauliBasisMatrix B F a)) ≤
      64 * E D + 3056640 * sourceLocalLoss bits ε η + 426760 * η := by
  dsimp only
  let e := coordinateMask j
  let E := sourceQuestionError S κ L first prep q
  let D := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
  let C := 64 * E D + 3056640 * sourceLocalLoss bits ε η + 426760 * η
  calc
    _ ≤ ∑ a, μ a * C := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (compiledPauliMatrix_fWord_error_of_score
        S κ L bits first B prep decode ε η hε hη hChsh hScore hHide wire hOut q hFit j a) (hμ a)
    _ = _ := by rw [← Finset.sum_mul, hNorm, one_mul]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalFiber


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram NativeProgramEncoding
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

theorem replaceComm {m a b : ℕ} (l : Fin a ↪ Fin m) (r : Fin b ↪ Fin m)
    (h : ∀ i j, l i ≠ r j) (x : Qubits m) (u : Qubits a) (v : Qubits b) :
    Steane.replaceBits l (Steane.replaceBits r x v) u = Steane.replaceBits r (Steane.replaceBits l x u) v := by
  funext i
  by_cases hl : ∃ j, l j = i
  · obtain ⟨j, rfl⟩ := hl
    rw [Steane.replaceBits_inside, Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => h j k hk.symm),
      Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hl]
    by_cases hr : ∃ j, r j = i
    · obtain ⟨j, rfl⟩ := hr
      rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ hr, Steane.replaceBits_outside _ _ _ _ hr,
        Steane.replaceBits_outside _ _ _ _ hl]

private theorem cvqcPrivate10_replaceThrough {m a b : ℕ} (l : Fin a ↪ Fin m) (r : Fin b ↪ Fin a)
    (x : Qubits m) (u : Qubits a) (v : Qubits b) :
    Steane.replaceBits l x (Steane.replaceBits r u v) =
      Steane.replaceBits (r.trans l) (Steane.replaceBits l x u) v := by
  funext i
  by_cases hl : ∃ j, l j = i
  · obtain ⟨j, rfl⟩ := hl
    rw [Steane.replaceBits_inside]
    by_cases hr : ∃ k, r k = j
    · obtain ⟨k, rfl⟩ := hr
      exact (Steane.replaceBits_inside r u v k).trans (Steane.replaceBits_inside _ _ _ k).symm
    · rw [Steane.replaceBits_outside _ _ _ _ hr,
        Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => hr ⟨k, l.injective hk⟩),
        Steane.replaceBits_inside]
  · have hr : ¬∃ k, (r.trans l) k = i := fun ⟨k, hk⟩ => hl ⟨r k, hk⟩
    rw [Steane.replaceBits_outside _ _ _ _ hl, Steane.replaceBits_outside _ _ _ _ hr,
      Steane.replaceBits_outside _ _ _ _ hl]

private theorem Loader.cvqcPrivate10_before_replace {m n gates reports j : ℕ} (L : Loader m n gates reports)
    (e : Fin j ↪ Fin m) (hSrc : ∀ i q, e i ≠ L.source q)
    (hGate : ∀ i q, e i ≠ gateProgramWires L.eval q) (hRead : ∀ i q, e i ≠ readoutProgramWires L.eval q)
    (x : Qubits m) (u : Qubits j) :
    L.before (Steane.replaceBits e x u) = Steane.replaceBits e (L.before x) u := by
  rw [NativeEvalProgram.Loader.before, NativeEvalProgram.Loader.before,
    NativeWireGather.gatherBasis_replace (addressLoad L) e hSrc hRead,
    NativeWireGather.gatherBasis_replace (gateLoad L) e hSrc hGate]

theorem Loader.before_data {m n gates reports j : ℕ} (L : Loader m n gates reports) (hFit : j ≤ n)
    (x : Qubits m) (u : Qubits j) :
    let e := (Fin.castLEEmb hFit).trans (dataWire L.eval)
    L.before (Steane.replaceBits e x u) = Steane.replaceBits e (L.before x) u := by
  let e := (Fin.castLEEmb hFit).trans (dataWire L.eval)
  apply Loader.cvqcPrivate10_before_replace L e
  · intro i q h
    exact L.sourceOffGate q _ h.symm
  · intro i q h
    have hi := congrArg Fin.val (L.eval.program.injective h)
    change i.val = n + (finProdFinEquiv.symm q).1.val * NativeProgramCode.recordWidth n +
      (finProdFinEquiv.symm q).2.val at hi
    have hl := i.isLt
    omega
  · intro i q h
    have he := (L.eval.dataAgreement (Fin.castLEEmb hFit i)).symm.trans h
    have hi := congrArg Fin.val (L.eval.readout.injective he)
    change i.val = n + reports + (finProdFinEquiv.symm q).1.val * n +
      (finProdFinEquiv.symm q).2.val at hi
    have hl := i.isLt
    omega

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- A spectator assignment is the fixed public-prefix basis assignment away
from the active Eval data and the retained reference. -/
def RoundBounds.initialSpectators (d : RoundBounds) (packet : Str)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (x : Qubits (d.width A)) : Prop :=
  ∀ j, (¬∃ i, d.evalInput A E hFit i = j) → (¬∃ i, d.reference A i = j) →
    x j = d.loadedBasis A packet j

private theorem cvqcPrivate10_initialState_evalFiber_all (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (x : Qubits (d.width A)) (y : Qubits E.N) :
    d.initialState A packet (Steane.replaceBits (d.evalInput A E hFit) x y) =
      if d.initialSpectators A packet E hFit x then
        initEval E d.source.k (sourceEPR d.source.k) (y, x ∘ d.reference A)
      else 0 := by
  classical
  by_cases h : d.initialSpectators A packet E hFit x
  · rw [if_pos h]
    exact d.initialState_evalFiber A packet hPacket E hFit hAux x h y
  · rw [if_neg h]
    let z := Steane.replaceBits (d.evalInput A E hFit) x y
    have hRun := d.run_beforeEval A packet hPacket z
    change d.initialState A packet z = _ at hRun
    change d.initialState A packet z = _
    rw [hRun]
    apply if_neg
    rintro ⟨_, hSpec⟩
    apply h
    intro j hj hr
    have hInput : ¬∃ i, d.quantumInput A i = j := by
      rintro ⟨i, hi⟩
      exact hj ⟨Fin.castLEEmb hAux i, (d.evalInput_aux A E hFit hAux i).trans hi⟩
    have hz := hSpec j hInput hr
    rw [show z j = x j from Steane.replaceBits_outside _ _ _ _ hj] at hz
    exact hz

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The classical spectator bits exclude precisely the Eval data, the retained
reference and the writable report. -/
def RoundBounds.sameSpectators (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (x y : Qubits (d.width A)) : Prop :=
  ∀ j, (¬∃ i, d.evalInput A E hFit i = j) → (¬∃ i, d.reference A i = j) →
    (¬∃ i, d.reportWires A i = j) → x j = y j

/-- The classical compiler affects only a Boolean spectator condition.
Within each such sector the full first-step amplitudes are those of the
original homomorphic circuit acting on the exact EPR and reference vector. -/
theorem firstStep_joint_eval_static (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    let e := d.evalInput A E hFit
    ∃ ready : Qubits (d.width A) → Prop,
      (∀ x y, d.sameSpectators A E hFit x y → (ready x ↔ ready y)) ∧ ∀ x,
      runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x =
        if ready x ∧ (x ∘ d.reportWires A = fun s => ((E.outW[s.val]?).map (x ∘ e)).getD false) then
          liftRun E.circ (initEval E d.source.k (sourceEPR d.source.k)) (x ∘ e, x ∘ d.reference A)
        else 0 := by
  classical
  let A := M.toTM2ComputableAux
  let L := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let loader := W.loader d.pipeline.fits
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet)
  let e := (Fin.castLEEmb hFit).trans (dataWire L)
  obtain ⟨b, _, _, hAmp⟩ := firstStep_eval_amplitude M d packet hPacket hTime hCap E hFit hG hRaw
  let sector (x : Qubits (d.width A)) := x ∘ d.evalBank A
  let cleared (x : Qubits (d.width A)) :=
    loader.before (Steane.replaceBits (reportWire L) (sector x) (fun _ => false))
  let base (x : Qubits (d.width A)) :=
    Steane.replaceBits (d.evalBank A) x (Steane.replaceBits W.localBank (cleared x) a)
  let live (x : Qubits (d.width A)) := installed L (evalWord E hFit) (evalRoute d.pipeline.reports E hFit) (sector x)
  let ready (x : Qubits (d.width A)) :=
    live x ∧ cleared x ∘ W.localBank = b ∧ d.initialSpectators A packet E hFit (base x)
  have hOff (i : Fin E.N) (j : Fin (d.pipeline.compilerWidth A)) : e i ≠ W.localBank j :=
    fun h => W.offGate j _ h.symm
  have hReportOffData (j : Fin d.pipeline.reports) (i : Fin E.N) : reportWire L j ≠ e i := by
    intro h
    have he := (L.dataAgreement (Fin.castLEEmb hFit i)).symm
    have hv := congrArg Fin.val (L.readout.injective (h.trans he.symm))
    change d.pipeline.data + j.val = i.val at hv
    have hi := i.isLt
    omega
  have hStatic (x y : Qubits (d.width A)) (h : d.sameSpectators A E hFit x y) : ready x ↔ ready y := by
    have hSector (j : Fin (d.pipeline.width A)) (hData : ¬∃ i, e i = j) (hReport : ¬∃ i, reportWire L i = j) :
        sector x j = sector y j := by
      apply h (d.evalBank A j)
      · rintro ⟨i, hi⟩
        exact hData ⟨i, (d.evalBank A).injective hi⟩
      · rintro ⟨i, hi⟩
        exact d.reference_off_eval A i j hi
      · rintro ⟨i, hi⟩
        exact hReport ⟨i, (d.evalBank A).injective hi⟩
    have hLive : live x ↔ live y := by
      apply installed_static L (evalWord E hFit) (evalRoute d.pipeline.reports E hFit) (sector y) (sector x)
      · intro i hi
        apply hSector
        · rintro ⟨j, hj⟩
          have he := congrArg Fin.val (L.program.injective hj)
          change j.val = i.val at he
          have hj := j.isLt
          omega
        · rintro ⟨j, hj⟩
          obtain ⟨k, hk, _⟩ := L.disjointBanks i _ hj.symm
          have he := congrArg Fin.val hk
          change i.val = k.val at he
          have hk := k.isLt
          omega
      · intro i hi
        apply hSector
        · rintro ⟨j, hj⟩
          have he := congrArg Fin.val (L.readout.injective ((L.dataAgreement (Fin.castLEEmb hFit j)).symm.trans hj))
          change j.val = i.val at he
          have hj := j.isLt
          omega
        · rintro ⟨j, hj⟩
          have he := congrArg Fin.val (L.readout.injective hj)
          change d.pipeline.data + j.val = i.val at he
          have hj := j.isLt
          omega
    have hClear :
        Steane.replaceBits (reportWire L) (sector y) (fun _ => false) =
          Steane.replaceBits e (Steane.replaceBits (reportWire L) (sector x) (fun _ => false)) (sector y ∘ e) := by
      funext j
      by_cases he : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := he
        rw [Steane.replaceBits_inside, Steane.replaceBits_outside _ _ _ _
          (fun ⟨r, hr⟩ => hReportOffData r i hr)]
        rfl
      · rw [Steane.replaceBits_outside _ _ _ _ he]
        by_cases hr : ∃ i, reportWire L i = j
        · obtain ⟨i, rfl⟩ := hr
          rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
        · rw [Steane.replaceBits_outside _ _ _ _ hr, Steane.replaceBits_outside _ _ _ _ hr, hSector j he hr]
    have hCleared : cleared y = Steane.replaceBits e (cleared x) (sector y ∘ e) := by
      dsimp only [cleared]
      rw [hClear]
      exact Loader.before_data loader hFit _ _
    have hCompiler : cleared x ∘ W.localBank = cleared y ∘ W.localBank := by
      rw [hCleared]
      funext j
      exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => hOff k j hk)).symm
    have hBase (j : Fin (d.width A)) (hj : ¬∃ i, d.evalInput A E hFit i = j)
        (hr : ¬∃ i, d.reference A i = j) : base x j = base y j := by
      dsimp only [base]
      by_cases hEval : ∃ i, d.evalBank A i = j
      · obtain ⟨i, rfl⟩ := hEval
        rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
        by_cases hLoc : ∃ k, W.localBank k = i
        · obtain ⟨k, rfl⟩ := hLoc
          rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
        · rw [Steane.replaceBits_outside _ _ _ _ hLoc, Steane.replaceBits_outside _ _ _ _ hLoc,
            hCleared, Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => hj ⟨k, congrArg (d.evalBank A) hk⟩)]
      · rw [Steane.replaceBits_outside _ _ _ _ hEval, Steane.replaceBits_outside _ _ _ _ hEval]
        exact h j hj hr (fun ⟨i, hi⟩ => hEval ⟨reportWire L i, hi⟩)
    have hSpec : d.initialSpectators A packet E hFit (base x) ↔ d.initialSpectators A packet E hFit (base y) := by
      constructor
      · intro hx j hj hr
        rw [← hBase j hj hr, hx j hj hr]
      · intro hy j hj hr
        rw [hBase j hj hr, hy j hj hr]
    dsimp only [ready]
    rw [hLive, hCompiler, hSpec]
  refine ⟨ready, hStatic, fun x => ?_⟩
  by_cases hLive : live x
  · have hInstalled := hLive
    obtain ⟨hg, hr, hProg, hRead⟩ := hInstalled
    have hRun := hAmp x hg hr hProg hRead
    let obs : Qubits d.pipeline.reports := fun s => ((E.outW[s.val]?).map (sector x ∘ e)).getD false
    let raw (u : Qubits E.N) := Steane.replaceBits e
      (Steane.replaceBits (reportWire L) (sector x) (fun _ => false)) u
    let expression (u : Qubits E.N) :=
      if (loader.before (raw u)) ∘ W.localBank = b then
        d.initialState A packet (Steane.replaceBits (d.evalBank A) x
          (Steane.replaceBits W.localBank (loader.before (raw u)) a))
      else 0
    have hExpr (u : Qubits E.N) : expression u =
        if cleared x ∘ W.localBank = b ∧ d.initialSpectators A packet E hFit (base x) then
          initEval E d.source.k (sourceEPR d.source.k) (u, x ∘ d.reference A)
        else 0 := by
      have hB : loader.before (raw u) = Steane.replaceBits e (cleared x) u :=
        Loader.before_data loader hFit _ u
      have hF : (loader.before (raw u)) ∘ W.localBank = cleared x ∘ W.localBank := by
        rw [hB]
        funext j
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => hOff i j hi)
      have hRest :
          Steane.replaceBits (d.evalBank A) x (Steane.replaceBits W.localBank (loader.before (raw u)) a) =
            Steane.replaceBits (d.evalInput A E hFit) (base x) u := by
        rw [hB, replaceComm W.localBank e (fun j i h => hOff i j h.symm), cvqcPrivate10_replaceThrough]
        rfl
      have hRef : base x ∘ d.reference A = x ∘ d.reference A := by
        funext j
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => d.reference_off_eval A j i hi.symm)
      change (if (loader.before (raw u)) ∘ W.localBank = b then _ else (0 : ℂ)) = _
      rw [hF, hRest, cvqcPrivate10_initialState_evalFiber_all A d packet hPacket E hFit hAux (base x) u, hRef]
      by_cases h : cleared x ∘ W.localBank = b <;> simp [h]
    have hEq : runLayered (d.firstStep A).circ
        (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) x =
        if sector x ∘ reportWire L = obs then runLayered E.circ expression (sector x ∘ e) else 0 := hRun
    rw [hEq]
    by_cases hReport : sector x ∘ reportWire L = obs
    · rw [if_pos hReport]
      have hR : x ∘ d.reportWires A = fun s => ((E.outW[s.val]?).map (x ∘ d.evalInput A E hFit)).getD false :=
        hReport
      by_cases hRest : cleared x ∘ W.localBank = b ∧ d.initialSpectators A packet E hFit (base x)
      · have hx : ready x := ⟨hLive, hRest⟩
        rw [if_pos ⟨hx, hR⟩]
        have hF : expression = fun u => initEval E d.source.k (sourceEPR d.source.k) (u, x ∘ d.reference A) :=
          funext fun u => (hExpr u).trans (if_pos hRest)
        rw [hF]
        rfl
      · have hx : ¬ ready x := fun hx => hRest hx.2
        rw [if_neg (fun h => hx h.1)]
        have hF : expression = 0 := funext fun u => (hExpr u).trans (if_neg hRest)
        rw [hF]
        exact congrFun (Steane.runLayered_zero E.circ) (sector x ∘ e)
    · have hR : ¬ (x ∘ d.reportWires A = fun s => ((E.outW[s.val]?).map (x ∘ d.evalInput A E hFit)).getD false) :=
        hReport
      rw [if_neg hReport, if_neg (fun h => hR h.2)]
  · have hZero : runLayered (d.firstStep A).circ
      (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) x = 0 := by
      by_contra h
      exact hLive (firstStep_installed M d packet hPacket hTime hCap E hFit hG hRaw x h)
    rw [hZero, if_neg (fun h => hLive h.1.1)]

theorem firstStep_joint_eval (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    let e := d.evalInput A E hFit
    ∃ ready : Qubits (d.width A) → Prop, ∀ x,
      runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x =
        if ready x ∧ (x ∘ d.reportWires A = fun s => ((E.outW[s.val]?).map (x ∘ e)).getD false) then
          liftRun E.circ (initEval E d.source.k (sourceEPR d.source.k)) (x ∘ e, x ∘ d.reference A)
        else 0 := by
  obtain ⟨ready, _, h⟩ := firstStep_joint_eval_static M d packet hPacket hTime hCap E hFit hAux hG hRaw
  exact ⟨ready, h⟩

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestMagicSquare


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate11_dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit
private abbrev cvqcPrivate11_reportPrefix : Fin 3 ↪ Fin 9 := Fin.castLEEmb (by decide)

private def cvqcPrivate11_lineBits (x : Qubits secondBodyWidth) : Qubits 3 :=
  x ∘ secondLayout.report ∘ cvqcPrivate11_reportPrefix

private def cvqcPrivate11_singleBit (x : Qubits secondBodyWidth) : Bool := x (secondLayout.report 0)

private theorem cvqcPrivate11_line_report (x : Qubits secondBodyWidth) : (bodyReport x).take 3 = List.ofFn (cvqcPrivate11_lineBits x) := by
  change (List.ofFn (x ∘ secondLayout.report)).take 3 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.ofFn_succ, List.take_succ_cons, List.ofFn_succ,
    List.take_succ_cons, List.take_zero]
  rfl

private theorem cvqcPrivate11_single_report (x : Qubits secondBodyWidth) : (bodyReport x).take 1 = [cvqcPrivate11_singleBit x] := by
  change (List.ofFn (x ∘ secondLayout.report)).take 1 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.take_zero]
  rfl

private theorem cvqcPrivate11_magic_report_accept (a b : Small 9) (column : Bool) (line slot : Fin 3)
    (x y : Qubits secondBodyWidth)
    (hBit : cvqcPrivate11_lineBits x slot = cvqcPrivate11_singleBit y)
    (hSign : xor (xor (cvqcPrivate11_lineBits x 0) (cvqcPrivate11_lineBits x 1)) (cvqcPrivate11_lineBits x 2) = (column && (line == 2))) :
    (magicLineTrial a b column line slot).acceptsReport (bodyReport x) (bodyReport y) = true := by
  let u := List.ofFn (cvqcPrivate11_lineBits x)
  have hu : u.length = 3 := List.length_ofFn
  have hRead (j : Fin 3) : u.getD j.val false = cvqcPrivate11_lineBits x j := by
    unfold u
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos j.isLt]
    rfl
  have h₀ : u.getD 0 false = cvqcPrivate11_lineBits x 0 := hRead 0
  have h₁ : u.getD 1 false = cvqcPrivate11_lineBits x 1 := hRead 1
  have h₂ : u.getD 2 false = cvqcPrivate11_lineBits x 2 := hRead 2
  cases column
  · change (magicLineTrial a b false line slot).accepts ((bodyReport x).take 3) ((bodyReport y).take 1) = true
    rw [cvqcPrivate11_line_report, cvqcPrivate11_single_report]
    change (decide (u.length = 3 ∧ 1 = 1) &&
      (u.getD slot.val false == cvqcPrivate11_singleBit y) &&
      (xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) == (false && (slot == 2)))) = true
    rw [hu, hRead, h₀, h₁, h₂, hBit, hSign]
    simp
  · change (magicLineTrial a b true line slot).accepts ((bodyReport x).take 3) ((bodyReport y).take 1) = true
    rw [cvqcPrivate11_line_report, cvqcPrivate11_single_report]
    change (decide (u.length = 3 ∧ 1 = 1) &&
      (u.getD slot.val false == cvqcPrivate11_singleBit y) &&
      (xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) == (true && (line == 2)))) = true
    rw [hu, hRead, h₀, h₁, h₂, hBit, hSign]
    simp

private def cvqcPrivate11_lineJobs (a b : Small 9) (column : Bool) (line : Fin 3) : List ObservableJob :=
  [(0, magicLineCell a b column line 0), (1, magicLineCell a b column line 1),
    (2, magicLineCell a b column line 2)]

private theorem cvqcPrivate11_magicLine_matrix (a b : Small 9) (column : Bool) (line slot : Fin 3)
    (h : (magicLineTrial a b column line slot).first.answerBits ≤ 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).first h) x i =
      if observableReadoutClean (cvqcPrivate11_lineJobs a b column line) x then
        magicLineProjector a b column line (cvqcPrivate11_lineBits x) (x ∘ cvqcPrivate11_dataPrefix) i
      else 0 := by
  cases column
  · exact threeObservable_matrix _ _ _ _ x i
  · exact threeObservable_matrix _ _ _ _ x i

private theorem cvqcPrivate11_magicPoint_matrix (a b : Small 9) (column : Bool) (line slot : Fin 3)
    (h : (magicLineTrial a b column line slot).second.answerBits ≤ 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    let q := magicLineCell a b column line slot
    nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).second h) x i =
      if observableReadoutClean [(0, q)] x then
        observableProjector q (cvqcPrivate11_singleBit x) (x ∘ cvqcPrivate11_dataPrefix) i
      else 0 := by
  cases column
  · exact smallObservable_matrix _ _ x i
  · exact smallObservable_matrix _ _ x i

private theorem cvqcPrivate11_distinct_sign_product (a b : Bool) (hne : a ≠ b) : answerSign a * answerSign b = -1 := by
  cases a <;> cases b <;> first | contradiction | norm_num [answerSign]

private theorem cvqcPrivate11_magic_report_zero (a b : Small 9) (hPair : MagicSquarePair a b) (column : Bool) (line slot : Fin 3)
    (h₁ : (magicLineTrial a b column line slot).first.answerBits ≤ 9)
    (h₂ : (magicLineTrial a b column line slot).second.answerBits ≤ 9)
    (x y : Qubits secondBodyWidth) (c : ℂ)
    (hFail : (magicLineTrial a b column line slot).acceptsReport (bodyReport x) (bodyReport y) = false) :
    let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).first h₁)
    let V := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).second h₂)
    eprOutput c U V y x = 0 := by
  dsimp only
  let J := magicLineProjector a b column line (cvqcPrivate11_lineBits x)
  let q := magicLineCell a b column line slot
  let K := observableProjector q (cvqcPrivate11_singleBit y)
  rw [eprOutput_selected c _ _ x y (x ∘ cvqcPrivate11_dataPrefix) (y ∘ cvqcPrivate11_dataPrefix) J K
    (observableReadoutClean (cvqcPrivate11_lineJobs a b column line) x) (observableReadoutClean [(0, q)] y)
    (cvqcPrivate11_magicLine_matrix a b column line slot h₁ x) (cvqcPrivate11_magicPoint_matrix a b column line slot h₂ y)]
  have hProj : K * Jᴴ = 0 := by
    by_cases hParity : xor (xor (cvqcPrivate11_lineBits x 0) (cvqcPrivate11_lineBits x 1)) (cvqcPrivate11_lineBits x 2) = (column && (line == 2))
    · have hDiff : cvqcPrivate11_lineBits x slot ≠ cvqcPrivate11_singleBit y := by
        intro he
        have ha := cvqcPrivate11_magic_report_accept a b column line slot x y he hParity
        rw [hFail] at ha
        exact Bool.noConfusion ha
      have hHerm : Jᴴ = J := magicLineProjector_hermitian a b hPair column line (cvqcPrivate11_lineBits x)
      have hSelect : observableMatrix q * J = answerSign (cvqcPrivate11_lineBits x slot) • J :=
        magicLineProjector_eigen a b hPair column line slot (cvqcPrivate11_lineBits x)
      have hProduct := cvqcPrivate11_distinct_sign_product (cvqcPrivate11_singleBit y) (cvqcPrivate11_lineBits x slot) hDiff.symm
      change observableProjector q (cvqcPrivate11_singleBit y) * Jᴴ = _
      rw [hHerm, observableProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
        hSelect, smul_smul, hProduct, neg_one_smul, add_neg_cancel, smul_zero]
    · have hZero : J = 0 := magicLineProjector_wrong_parity a b hPair column line (cvqcPrivate11_lineBits x) hParity
      rw [hZero, Matrix.conjTranspose_zero, Matrix.mul_zero]
  rw [hProj, Matrix.zero_apply, mul_zero, ite_self]

/-- The physically compiled line and cell instruments attain perfect
completeness for every signed row and column of their Magic Square. -/
theorem idealMagicSquare_perfect (a b : Small 9) (hPair : MagicSquarePair a b) (column : Bool) (line slot : Fin 3)
    (h : (magicLineTrial a b column line slot).WithinFrame) :
    idealSourceTrialScore (magicLineTrial a b column line slot) h = 1 := by
  let t := magicLineTrial a b column line slot
  let h₁ := (secondQuestion_fits _ h.1).1
  let h₂ := (secondQuestion_fits _ h.2).1
  let C := questionCircuit secondLayout t.first h₁
  let D := questionCircuit secondLayout t.second h₂
  let A := nativeSeedMatrix basisBodyFit C
  let B := nativeSeedMatrix basisBodyFit D
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  unfold idealSourceTrialScore
  rw [← nativePair_mass C D]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c A B y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c A B y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c A B y x = 0 :=
      cvqcPrivate11_magic_report_zero a b hPair column line slot h₁ h₂ x y c (Bool.eq_false_of_not_eq_true hAccept)
    simp [hz]

def sameQuestionTrial (q : Question 9) : Trial 9 := ⟨q, q, fun a b => a == b⟩

theorem idealSameQuestion_of_zero (q : Question 9) (h : (sameQuestionTrial q).WithinFrame)
    (hZero : ∀ (x y : Qubits secondBodyWidth),
      (bodyReport x).take q.answerBits ≠ (bodyReport y).take q.answerBits →
      let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout q (secondQuestion_fits _ h.1).1)
      eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11) U U y x = 0) :
    idealSourceTrialScore (sameQuestionTrial q) h = 1 := by
  let t := sameQuestionTrial q
  let C := questionCircuit secondLayout q (secondQuestion_fits _ h.1).1
  let U := nativeSeedMatrix basisBodyFit C
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hAnswer : q.answerBits ≤ 9 := (secondQuestion_fits _ h.1).1
  unfold idealSourceTrialScore
  rw [← nativePair_mass C C]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U U y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U U y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U U y x = 0 := by
      apply hZero x y
      intro hEq
      apply hAccept
      have hLen (z : Qubits secondBodyWidth) : ((bodyReport z).take q.answerBits).length = q.answerBits := by
        rw [List.length_take, show (bodyReport z).length = 9 from List.length_ofFn]
        exact Nat.min_eq_left hAnswer
      change (decide (((bodyReport x).take q.answerBits).length = q.answerBits ∧
          ((bodyReport y).take q.answerBits).length = q.answerBits) &&
        ((bodyReport x).take q.answerBits == (bodyReport y).take q.answerBits)) = true
      rw [hLen, hLen, hEq]
      simp
    simp [hz]

theorem idealSameObservable_perfect (q : Observable 9) (hSq : observableMatrix q * observableMatrix q = 1)
    (h : (sameQuestionTrial (.small q)).WithinFrame) :
    idealSourceTrialScore (sameQuestionTrial (.small q)) h = 1 := by
  apply idealSameQuestion_of_zero
  intro x y hDiff
  change (bodyReport x).take 1 ≠ (bodyReport y).take 1 at hDiff
  rw [cvqcPrivate11_single_report, cvqcPrivate11_single_report] at hDiff
  have hn : cvqcPrivate11_singleBit y ≠ cvqcPrivate11_singleBit x := fun he => hDiff (congrArg (fun z => [z]) he.symm)
  dsimp only
  let P := observableProjector q (cvqcPrivate11_singleBit x)
  let Q := observableProjector q (cvqcPrivate11_singleBit y)
  let hFit := (secondQuestion_fits (Question.small q) h.1).1
  let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (.small q) hFit)
  change eprOutput _ U U y x = 0
  rw [eprOutput_selected _ U U x y (x ∘ cvqcPrivate11_dataPrefix) (y ∘ cvqcPrivate11_dataPrefix) P Q
    (observableReadoutClean [(0, q)] x) (observableReadoutClean [(0, q)] y)
    (smallObservable_matrix q hFit x) (smallObservable_matrix q hFit y)]
  have hP : Pᴴ = P := observableProjector_hermitian q (cvqcPrivate11_singleBit x) hSq
  have hQ : Q * P = 0 := observableProjector_conflicting q _ _ hSq hn
  rw [hP, hQ, Matrix.zero_apply, mul_zero, ite_self]

theorem idealSameMagicLine_perfect (a b : Small 9) (hPair : MagicSquarePair a b)
    (column : Bool) (line slot : Fin 3) (h : (sameQuestionTrial (magicLineTrial a b column line slot).first).WithinFrame) :
    idealSourceTrialScore (sameQuestionTrial (magicLineTrial a b column line slot).first) h = 1 := by
  apply idealSameQuestion_of_zero
  intro x y hDiff
  have hWidth : (magicLineTrial a b column line slot).first.answerBits = 3 := by cases column <;> rfl
  rw [hWidth, cvqcPrivate11_line_report, cvqcPrivate11_line_report] at hDiff
  have hNe : cvqcPrivate11_lineBits y ≠ cvqcPrivate11_lineBits x := fun he => hDiff (congrArg List.ofFn he.symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hNe
  dsimp only
  let P := magicLineProjector a b column line (cvqcPrivate11_lineBits x)
  let Q := magicLineProjector a b column line (cvqcPrivate11_lineBits y)
  let hFit := (secondQuestion_fits (magicLineTrial a b column line slot).first h.1).1
  let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).first hFit)
  change eprOutput _ U U y x = 0
  rw [eprOutput_selected _ U U x y (x ∘ cvqcPrivate11_dataPrefix) (y ∘ cvqcPrivate11_dataPrefix) P Q
    (observableReadoutClean (cvqcPrivate11_lineJobs a b column line) x) (observableReadoutClean (cvqcPrivate11_lineJobs a b column line) y)
    (cvqcPrivate11_magicLine_matrix a b column line slot hFit x) (cvqcPrivate11_magicLine_matrix a b column line slot hFit y)]
  have hP : Pᴴ = P := magicLineProjector_hermitian a b hPair column line (cvqcPrivate11_lineBits x)
  have hQ : Q * P = 0 := magicLineProjector_conflicting a b hPair column line (cvqcPrivate11_lineBits y) (cvqcPrivate11_lineBits x) j hj
  rw [hP, hQ, Matrix.zero_apply, mul_zero, ite_self]

theorem idealMagicSquare_wrapper_perfect (a b : Small 9) (hPair : MagicSquarePair a b)
    (column : Bool) (line slot : Fin 3) (consistent marginal : Bool)
    (h : (wrapConsistency (magicLineTrial a b column line slot) consistent marginal).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (magicLineTrial a b column line slot) consistent marginal) h = 1 := by
  cases consistent
  · exact idealMagicSquare_perfect a b hPair column line slot h
  · cases marginal
    · exact idealSameMagicLine_perfect a b hPair column line slot h
    · have hSquare := magicLine_square a b hPair column line slot
      cases column
      · exact idealSameObservable_perfect _ hSquare h
      · exact idealSameObservable_perfect _ hSquare h

theorem idealAnticommutation_wrapper_perfect (a b : Small 9) (hPair : MagicSquarePair a b)
    (row col : Fin 3) (useColumn consistent marginal : Bool)
    (h : (wrapConsistency (anticommutation a b row col useColumn) consistent marginal).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (anticommutation a b row col useColumn) consistent marginal) h = 1 := by
  cases useColumn
  · exact idealMagicSquare_wrapper_perfect a b hPair false row col consistent marginal h
  · exact idealMagicSquare_wrapper_perfect a b hPair true col row consistent marginal h

theorem magicSquarePair_parity (p q : ParityLabel 9)
    (h : parityMatrix p.1 p.2 * parityMatrix q.1 q.2 = -(parityMatrix q.1 q.2 * parityMatrix p.1 p.2)) :
    MagicSquarePair (.parity p) (.parity q) := by
  constructor <;> simp only [observableMatrix_parity]
  · exact parityWithAux_square p.1 p.2
  · exact parityWithAux_square q.1 q.2
  · exact parityWithAux_commutes_X p squareFlag (by decide)
  · exact parityWithAux_commutes_Z p squareFlag (by decide)
  · exact parityWithAux_commutes_X q squareFlag (by decide)
  · exact parityWithAux_commutes_Z q squareFlag (by decide)
  · have he := parityWithAux_swap p q (-1) (by simpa only [neg_one_smul] using h)
    rw [neg_one_smul] at he
    rw [he, neg_neg]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMeasuredPhase


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem measuredFWord_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hConj : conjugationGateBudget B ≤ gates) (hPhase : phaseTransferGateBudget B ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q (compiledPauliMatrix B j (ExtendedPauli.fWord a) - pauliBasisMatrix B F a) ≤
      4413346816 * sourceLocalLoss bits ε η + 1065685768 * η := by
  have hMixed := conjugationYX_FG_error_of_score S κ L bits first B prep decode ε η hChsh hScore
    (hHide.mono hConj) hComb wire hOut q hFit (coordinateMask j)
  have h := compiledPauliMatrix_fWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    (hHide.mono hPhase) wire hOut q hFit j a
  dsimp only at h
  linarith only [h, hMixed]

/-- The actual native phase operator commutes with each parity in the two
tested triples up to a defect controlled by the full source score. -/
theorem measuredPhase_commutator_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hConj : conjugationGateBudget B ≤ gates) (hPhase : phaseTransferGateBudget B ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (p : TestedParity) :
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    let Δ := pauliPhaseOperator B j
    sourceQuestionError S κ L first prep q (W * Δ - Δ * W) ≤ 6624264832 * sourceLocalLoss bits ε η + 1599121264 * η := by
  rcases p with ⟨group, i, b⟩
  let e := coordinateMask j
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let Δ := pauliPhaseOperator B j
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hMixed : E (pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e) ≤
      68910784 * δ + 16644672 * η := conjugationYX_FG_error_of_score S κ L bits first B prep decode ε η hChsh hScore
    (hHide.mono hConj) hComb wire hOut q hFit e
  have hIdx : ∃ pos, phaseAxisIndex group pos = i := by cases group <;> revert i <;> decide
  obtain ⟨pos, hIdx⟩ := hIdx
  have hΔ : phaseMaskMatrix B e = Δ := phaseMaskMatrix_coordinate B j
  change E (pauliBasisMatrix B (sourceAxes group i) b * Δ - Δ * pauliBasisMatrix B (sourceAxes group i) b) ≤
    6624264832 * δ + 1599121264 * η
  rw [← hIdx, ← hΔ]
  cases group with
  | false =>
    have h := phaseTriple_commutation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono hPhase) wire hOut q hFit false e b pos
    dsimp only at h
    change E (pauliBasisMatrix B (sourceAxes false (phaseAxisIndex false pos)) b * phaseMaskMatrix B e -
      phaseMaskMatrix B e * pauliBasisMatrix B (sourceAxes false (phaseAxisIndex false pos)) b) ≤
      1188608 * δ + 165952 * η at h
    linarith only [h, hδ, hη]
  | true =>
    have h := phaseMask_commutation_other_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono hPhase) wire hOut q hFit e b pos
    dsimp only at h
    change E (pauliBasisMatrix B (sourceAxes true (phaseAxisIndex true pos)) b * phaseMaskMatrix B e -
      phaseMaskMatrix B e * pauliBasisMatrix B (sourceAxes true (phaseAxisIndex true pos)) b) ≤
      96 * E (pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e) +
      8829568 * δ + 1232752 * η at h
    linarith only [h, hMixed]

theorem measuredPhasePower_commutator_suffix_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hConj : conjugationGateBudget B ≤ gates) (hPhase : phaseTransferGateBudget B ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (t : ZMod 4) (p : TestedParity) (xs : List TestedParity)
    (hSize : (8 + 2 * xs.length) * parityFactorBudget B + 6 ≤ gates) :
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    let Q := pauliPhasePower B j t
    let tail := largeParityProduct B (xs.map TestedParity.factor)
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let k := (2 : ℝ)^xs.length
    E ((W * Q - Q * W) * tail) ≤ k * (6624264832 * δ + 1599121264 * η) + (k - 1) * (32 * δ + 12 * η) := by
  let W := pauliBasisMatrix B p.factor.1 p.factor.2
  let Q := pauliPhasePower B j t
  let Δ := pauliPhaseOperator B j
  let tail := largeParityProduct B (xs.map TestedParity.factor)
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let k := (2 : ℝ)^xs.length
  let sign := answerSign (t.val.testBit 1)
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hk : 1 ≤ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  change E ((W * Q - Q * W) * tail) ≤ k * (6624264832 * δ + 1599121264 * η) + (k - 1) * (32 * δ + 12 * η)
  cases hLow : t.val.testBit 0
  · have hQ : Q = sign • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by simp only [Q, pauliPhasePower, hLow, Bool.false_eq_true, if_false, sign]
    rw [hQ, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, sub_self, Matrix.zero_mul]
    have he : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    rw [he]
    have hk₀ : 0 ≤ k := zero_le_one.trans hk
    have hk' : 0 ≤ k - 1 := sub_nonneg.mpr hk
    positivity
  · have hQ : Q = sign • Δ := by simp only [Q, pauliPhasePower, hLow, if_true, sign, Δ]
    rw [hQ, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_mul]
    have hSign : E (sign • ((W * Δ - Δ * W) * tail)) = E ((W * Δ - Δ * W) * tail) :=
      sourceQuestionError_sign _ _ _ _ _ _ _ _
    rw [hSign]
    let u := p.factor :: anchorFactors j
    let v := anchorFactors j ++ [p.factor]
    have hLen : (u.length + v.length + 2 * xs.length) * parityFactorBudget B + 6 ≤ gates := hSize
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
      gates hHide wire hOut q hFit u v false xs hLen
    have hMatrix₁ : largeParityProduct B u = W * Δ := by
      change W * largeParityProduct B (anchorFactors j) = _
      rw [product_anchorFactors]
    have hMatrix₂ : largeParityProduct B v = Δ * W := by
      unfold v
      rw [largeParityProduct_append, product_anchorFactors]
      simp only [largeParityProduct, mul_one, W, Δ]
    dsimp only at h
    rw [hMatrix₁, hMatrix₂, show answerSign false = (1 : ℂ) from rfl, one_smul] at h
    have hLocal : E (W * Δ - Δ * W) ≤ 6624264832 * δ + 1599121264 * η :=
      measuredPhase_commutator_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore gates hConj hPhase
        hHide hComb wire hOut q hFit j p
    change E ((W * Δ - Δ * W) * tail) ≤ k * E (W * Δ - Δ * W) + (k - 1) * (32 * δ + 12 * η) at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hLocal (zero_le_one.trans hk)) le_rfl)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceSchedule


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeRoundSerializer HonestSourceEval
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The reserved suffix supplies a fresh question selector, work wires and
reports for the honest second response. Its eleven data inputs are shared. -/
abbrev scheduleWidth (d : RoundBounds) (capacity : ℕ) : ℕ :=
  d.width A + secondCoreWidth capacity

def firstBank (d : RoundBounds) (capacity : ℕ) : Fin (d.width A) ↪ Fin (scheduleWidth A d capacity) :=
  Fin.castAddEmb _

def referenceBank (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) :
    Fin 11 ↪ Fin (scheduleWidth A d capacity) :=
  (Fin.castLEEmb hK).trans ((d.reference A).trans (firstBank A d capacity))

private abbrev cvqcPrivate13_referenceSlot (capacity : ℕ) (i : Fin (secondCoreWidth capacity)) : Prop :=
  questionWires capacity ≤ i.val ∧ i.val < questionWires capacity + 11

/-- The Bob body shares only its eleven source and auxiliary Bell references
with the first step. The rest are initialized on a fresh disjoint suffix. -/
def secondBank (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) :
    Fin (secondCoreWidth capacity) ↪ Fin (scheduleWidth A d capacity) where
  toFun i :=
    if hi : cvqcPrivate13_referenceSlot capacity i then
      referenceBank A d capacity hK ⟨i.val - questionWires capacity, by
        have h := hi.2
        omega⟩
    else Fin.natAdd (d.width A) i
  inj' i j he := by
    dsimp only at he
    by_cases hi : cvqcPrivate13_referenceSlot capacity i <;> by_cases hj : cvqcPrivate13_referenceSlot capacity j
    · rw [dif_pos hi, dif_pos hj] at he
      have hv := congrArg Fin.val ((referenceBank A d capacity hK).injective he)
      change i.val - questionWires capacity = j.val - questionWires capacity at hv
      have hil := hi.1
      have hjl := hj.1
      apply Fin.ext
      omega
    · rw [dif_pos hi, dif_neg hj] at he
      have hv := congrArg Fin.val he
      change d.pipeline.width A + (i.val - questionWires capacity) =
        d.pipeline.width A + d.source.k + j.val at hv
      have hI := hi.2
      omega
    · rw [dif_neg hi, dif_pos hj] at he
      have hv := congrArg Fin.val he
      change d.pipeline.width A + d.source.k + i.val =
        d.pipeline.width A + (j.val - questionWires capacity) at hv
      have hJ := hj.2
      omega
    · rw [dif_neg hi, dif_neg hj] at he
      have hv := congrArg Fin.val he
      change d.width A + i.val = d.width A + j.val at hv
      exact Fin.ext (by omega)

theorem secondBank_number (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) (i : Fin (secondCoreWidth capacity)) :
    (secondBank A d capacity hK i).val =
      if i.val < questionWires capacity then d.width A + i.val
      else if i.val < questionWires capacity + 11 then d.pipeline.width A + (i.val - questionWires capacity)
      else d.width A + i.val := by
  by_cases h₁ : i.val < questionWires capacity
  · have h : ¬cvqcPrivate13_referenceSlot capacity i := fun hi => (Nat.not_le_of_lt h₁) hi.1
    rw [show secondBank A d capacity hK i = Fin.natAdd (d.width A) i from dif_neg h, if_pos h₁]
    rfl
  · rw [if_neg h₁]
    by_cases h₂ : i.val < questionWires capacity + 11
    · have h : cvqcPrivate13_referenceSlot capacity i := ⟨by omega, h₂⟩
      have he : secondBank A d capacity hK i = referenceBank A d capacity hK
          ⟨i.val - questionWires capacity, by omega⟩ := dif_pos h
      rw [he, if_pos h₂]
      rfl
    · have h : ¬cvqcPrivate13_referenceSlot capacity i := fun hi => h₂ hi.2
      rw [show secondBank A d capacity hK i = Fin.natAdd (d.width A) i from dif_neg h, if_neg h₂]
      rfl

theorem secondBank_reference (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) (i : Fin 11) :
    secondBank A d capacity hK (NativeFiniteChoice.bodyWire secondBodyWidth (questionWires capacity)
      (Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth) i)) = referenceBank A d capacity hK i := by
  let j := NativeFiniteChoice.bodyWire secondBodyWidth (questionWires capacity) (Fin.castLEEmb (by decide) i)
  have hj : cvqcPrivate13_referenceSlot capacity j := by
    change questionWires capacity ≤ questionWires capacity + i.val ∧
      questionWires capacity + i.val < questionWires capacity + 11
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  change (if h : cvqcPrivate13_referenceSlot capacity j then referenceBank A d capacity hK ⟨j.val - questionWires capacity, _⟩
    else Fin.natAdd (d.width A) j) = _
  rw [dif_pos hj]
  apply congrArg (referenceBank A d capacity hK)
  exact Fin.ext (Nat.add_sub_cancel_left ..)

private theorem cvqcPrivate13_secondBank_off_first (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (j : Fin (secondCoreWidth capacity)) (hj : ¬cvqcPrivate13_referenceSlot capacity j) :
    ¬∃ i, firstBank A d capacity i = secondBank A d capacity hK j := by
  rintro ⟨i, hi⟩
  have hFresh : secondBank A d capacity hK j = Fin.natAdd (d.width A) j := dif_neg hj
  rw [hFresh] at hi
  have hv := congrArg Fin.val hi
  change i.val = d.width A + j.val at hv
  have hI := i.isLt
  omega

def attachedFirst (d : RoundBounds) (capacity : ℕ) : RoundStep (scheduleWidth A d capacity) where
  inW := (d.firstStep A).inW.map (firstBank A d capacity)
  circ := singletonLayers (Steane.embedCircuit (firstBank A d capacity) (d.firstStep A).circ)
  outW := (d.firstStep A).outW.map (firstBank A d capacity)

def attachedSecond (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) :
    RoundStep (scheduleWidth A d capacity) where
  inW := (honestSecondStep capacity).inW.map (secondBank A d capacity hK)
  circ := singletonLayers (Steane.embedCircuit (secondBank A d capacity hK) (honestSecondStep capacity).circ)
  outW := (honestSecondStep capacity).outW.map (secondBank A d capacity hK)

def twoStepProver (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) : Prover :=
  ⟨scheduleWidth A d capacity, [attachedFirst A d capacity, attachedSecond A d capacity hK]⟩

theorem twoStepProver_valid (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) :
    (twoStepProver A d capacity hK).Valid := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · have h := d.firstStep_valid A
    exact ⟨h.1.map (firstBank A d capacity).injective, h.2.1.map (firstBank A d capacity).injective,
      singletonLayers_layerOk _⟩
  · obtain rfl := List.mem_singleton.mp hs
    have h := honestSecondStep_valid capacity
    exact ⟨h.1.map (secondBank A d capacity hK).injective, h.2.1.map (secondBank A d capacity hK).injective,
      singletonLayers_layerOk _⟩

/-- The pure first-response state after its physical ciphertext report. -/
def afterFirstReport (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (a : Qubits (attachedFirst A d capacity).outW.length) : QState (scheduleWidth A d capacity) :=
  let first := attachedFirst A d capacity
  project first.outW a (runLayered first.circ (loadX first.inW (padEnc packet)
    (zeroState (scheduleWidth A d capacity))))

private theorem cvqcPrivate13_afterFirst_fresh (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (a : Qubits (attachedFirst A d capacity).outW.length) (x : Qubits (scheduleWidth A d capacity))
    (j : Fin (scheduleWidth A d capacity)) (hOutside : ¬∃ i, firstBank A d capacity i = j)
    (hOne : x j = true) : afterFirstReport A d capacity packet a x = 0 := by
  let e := firstBank A d capacity
  have hZero (y : Qubits (d.width A)) : zeroState (scheduleWidth A d capacity) (Steane.replaceBits e x y) = 0 := by
    apply if_neg
    intro he
    have h := congrFun he j
    rw [Steane.replaceBits_outside _ _ _ _ hOutside, hOne] at h
    exact Bool.noConfusion h
  unfold afterFirstReport project
  split
  · change runLayered (singletonLayers (Steane.embedCircuit e (d.firstStep A).circ))
      (loadX ((d.firstStep A).inW.map e) (padEnc packet) (zeroState (scheduleWidth A d capacity))) x = 0
    rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded]
    rw [show (fun y => zeroState (scheduleWidth A d capacity) (Steane.replaceBits e x y)) = 0 from funext hZero]
    change runLayered (d.firstStep A).circ (fun _ => 0) _ = 0
    rw [Steane.runLayered_zero]
  · rfl

private theorem cvqcPrivate13_attachedSecond_fresh_state (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (packet : Str) (a : Qubits (attachedFirst A d capacity).outW.length)
    (x : Qubits (scheduleWidth A d capacity)) :
    let e := secondBank A d capacity hK
    let φ := afterFirstReport A d capacity packet a
    ∃ body : QState secondBodyWidth, (fun y => φ (Steane.replaceBits e x y)) = freshSecondState capacity body := by
  let e := secondBank A d capacity hK
  let φ := afterFirstReport A d capacity packet a
  let ψ := fun y => φ (Steane.replaceBits e x y)
  have hFresh (j : Fin (secondCoreWidth capacity)) (hj : ¬cvqcPrivate13_referenceSlot capacity j)
      (y : Qubits (secondCoreWidth capacity)) (hy : y j = true) : ψ y = 0 := by
    apply cvqcPrivate13_afterFirst_fresh A d capacity packet a _ (e j) (cvqcPrivate13_secondBank_off_first A d capacity hK j hj)
    rw [Steane.replaceBits_inside, hy]
  exact NativeFiniteChoice.exists_blank_state (questionWires capacity) ψ
    (fun y i => hFresh _ (by
      intro h
      have hh : questionWires capacity ≤ i.val := h.1
      have hi := i.isLt
      omega) y)
    (fun y i => hFresh _ (by
      intro h
      have hh : questionWires capacity + secondBodyWidth + i.val < questionWires capacity + 11 := h.2
      change questionWires capacity + 22 + i.val < questionWires capacity + 11 at hh
      omega) y)

/-- The physically attached second step uses the same retained reference
state, a fresh selector, and the nine-bit outcome instruments. -/
theorem attachedSecond_run (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (packet : Str) (a : Qubits (attachedFirst A d capacity).outW.length)
    (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ capacity)
    (x : Qubits (scheduleWidth A d capacity)) :
    let S := attachedSecond A d capacity hK
    let e := secondBank A d capacity hK
    let φ := afterFirstReport A d capacity packet a
    ∃ body : QState secondBodyWidth,
      ((fun y => φ (Steane.replaceBits e x y)) = freshSecondState capacity body) ∧
      runLayered S.circ (loadX S.inW (padEnc q.code) φ) x =
        NativeFiniteChoice.state (questionWires capacity) (fun b =>
          if b = paddedBank capacity q.code then runLayered (questionCircuit secondLayout q hAnswer) body
          else 0) (x ∘ e) := by
  let e := secondBank A d capacity hK
  let φ := afterFirstReport A d capacity packet a
  let ψ := fun y => φ (Steane.replaceBits e x y)
  obtain ⟨body, hBody⟩ := cvqcPrivate13_attachedSecond_fresh_state A d capacity hK packet a x
  change ψ = freshSecondState capacity body at hBody
  refine ⟨body, hBody, ?_⟩
  change runLayered (singletonLayers (Steane.embedCircuit e (honestSecondStep capacity).circ))
    (loadX ((honestSecondStep capacity).inW.map e) (padEnc q.code) φ) x = _
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded]
  change runLayered (honestSecondStep capacity).circ
    (loadX (honestSecondStep capacity).inW (padEnc q.code) ψ) (x ∘ e) = _
  rw [hBody]
  exact congrFun (honestSecondStep_run capacity q hAnswer hCode body) (x ∘ e)

private theorem cvqcPrivate13_questionBranch_empty (capacity : ℕ) : questionBranch capacity (paddedBank capacity []) = [] := by
  classical
  unfold questionBranch
  apply dif_neg
  rintro ⟨q, _, hL, he⟩
  have hCode := congrArg unpadBank he
  rw [unpadBank_paddedBank, unpadBank_paddedBank, List.take_of_length_le hL, List.take_nil] at hCode
  cases q <;> simp [Question.code, tup, unary, selfDelim] at hCode

private theorem cvqcPrivate13_honestSecondStep_empty (capacity : ℕ) (body : QState secondBodyWidth) :
    runLayered (honestSecondStep capacity).circ
      (loadX (honestSecondStep capacity).inW (padEnc []) (freshSecondState capacity body)) =
        freshSecondState capacity body := by
  rw [honestSecondStep, singletonLayers_run]
  calc
    _ = NativeFiniteChoice.state (questionWires capacity) (fun b => if b = paddedBank capacity [] then
        runLayered (questionBranch capacity (paddedBank capacity [])) body else 0) :=
      NativeFiniteChoice.circuit_load_run (questionWires capacity) (questionBranch capacity) (padEnc []) body
    _ = _ := by rw [cvqcPrivate13_questionBranch_empty]; rfl

/-- The reserved second exchange for a preparation sees an empty message.
It leaves the branch state intact and returns the fixed zero reply. -/
theorem attachedSecond_empty (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (packet : Str) (a : Qubits (attachedFirst A d capacity).outW.length) :
    let second := attachedSecond A d capacity hK
    let φ := afterFirstReport A d capacity packet a
    let next := runLayered second.circ (loadX second.inW (padEnc []) φ)
    next = φ ∧ ∀ b : Qubits second.outW.length, project second.outW b next =
      if b = (fun _ => false) then φ else 0 := by
  let second := attachedSecond A d capacity hK
  let φ := afterFirstReport A d capacity packet a
  let e := secondBank A d capacity hK
  have hRun : runLayered second.circ (loadX second.inW (padEnc []) φ) = φ := by
    funext x
    obtain ⟨body, hBody⟩ := cvqcPrivate13_attachedSecond_fresh_state A d capacity hK packet a x
    change runLayered (singletonLayers (Steane.embedCircuit e (honestSecondStep capacity).circ))
      (loadX ((honestSecondStep capacity).inW.map e) (padEnc []) φ) x = φ x
    rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded, hBody, cvqcPrivate13_honestSecondStep_empty]
    have hReplace : Steane.replaceBits e x (x ∘ e) = x := by
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        exact Steane.replaceBits_inside _ _ _ _
      · exact Steane.replaceBits_outside _ _ _ _ hj
    rw [← hBody]
    change φ (Steane.replaceBits e x (x ∘ e)) = φ x
    rw [hReplace]
  refine ⟨hRun, ?_⟩
  intro b
  rw [hRun]
  apply project_fixedReport
  intro x hx j
  have hj : x (second.outW.get j) ≠ true := by
    intro hOne
    apply hx
    have hLen : second.outW.length = 9 := by
      simp only [second, attachedSecond, List.length_map, honestSecondStep_report_width]
    let i : Fin 9 := Fin.cast hLen j
    have hWire : second.outW.get j = e (secondReportWire capacity i) := by
      change ((List.ofFn (secondReportWire capacity)).map e)[j.val] = _
      simp only [List.getElem_map, List.getElem_ofFn]
      rfl
    have hNonRef : ¬cvqcPrivate13_referenceSlot capacity (secondReportWire capacity i) := by
      intro h
      have hlt := h.2
      change questionWires capacity + (12 + i.val) < questionWires capacity + 11 at hlt
      omega
    have hOff : ¬∃ k, firstBank A d capacity k = second.outW.get j := by
      rw [hWire]
      exact cvqcPrivate13_secondBank_off_first A d capacity hK _ hNonRef
    exact cvqcPrivate13_afterFirst_fresh A d capacity packet a x _ hOff hOne
  exact Bool.eq_false_of_not_eq_true hj

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNXYGeneratorNormal


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def xyWord (useY : Bool) (d : Qubits 9) : ExtendedPauli 9 :=
  if useY then ExtendedPauli.yWord d else ExtendedPauli.xWord d

def xyAxis (useY : Bool) : Axis := if useY then Y else X

def xyRightMask (useY : Bool) (g d : Qubits 9) : Qubits 9 :=
  if useY then remainderMask g d else overlapMask g d

def xyRightSign (useY : Bool) (g z d : Qubits 9) : Bool :=
  xor (dotBits z d) (if useY then false else dotBits g d)

theorem rightMul_xyWord_word (h : ExtendedPauli 9) (useY : Bool) (d : Qubits 9) :
    let g := fun i => (h.word i).g
    let c := xyRightMask useY g d
    (h * xyWord useY d).word = fun i =>
      ⟨xor (h.word i).x (d i), g i, xor (c i) (h.word i).z⟩ := by
  dsimp only
  funext i
  rw [ExtendedPauli.mul_word]
  cases useY <;> cases hz : (h.word i).z <;> cases hg : (h.word i).g <;> cases hd : d i <;>
    simp [xyWord, xyRightMask, ExtendedPauli.xWord, ExtendedPauli.yWord, ExtendedPauliLetter.product,
      overlapMask, remainderMask, hz, hg, hd]

private theorem cvqcPrivate14_weight_overlap_toNat {k : ℕ} (a b : Qubits k) :
    (∑ i : Fin k, (a i && b i).toNat) = hammingWeight (overlapMask a b) := by
  calc
    _ = ∑ i : Fin k, if overlapMask a b i = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold overlapMask
      cases a i <;> cases b i <;> rfl
    _ = _ := Finset.sum_boole _ _

private theorem cvqcPrivate14_weightOverlap_double (a b : Qubits 9) :
    2 * (hammingWeight (overlapMask a b) : ZMod 4) = if dotBits a b then 2 else 0 := by
  have h (t : ZMod 4) : 2 * t = if t.val.testBit 0 then 2 else 0 := by decide +revert
  rw [h, (weight_phase_bits (overlapMask a b)).1, overlap_parity]

private theorem cvqcPrivate14_centralSign_add (a b : Bool) :
    (if a then (2 : ZMod 4) else 0) + (if b then 2 else 0) = if xor a b then 2 else 0 := by
  cases a <;> cases b <;> decide

/-- Exact central exponent after multiplying the group word by X or Y. -/
theorem rightMul_xyWord_phase (h : ExtendedPauli 9) (useY : Bool) (d : Qubits 9) :
    let g := fun i => (h.word i).g
    let z := fun i => (h.word i).z
    let c := xyRightMask useY g d
    let sign := xyRightSign useY g z d
    (h * xyWord useY d).phase = h.phase + (hammingWeight c : ZMod 4) + (if sign then 2 else 0) := by
  let g := fun i => (h.word i).g
  let z := fun i => (h.word i).z
  let C := overlapMask g d
  let D := remainderMask g d
  let Z : ZMod 4 := if dotBits z d then 2 else 0
  have hTerm (i : Fin 9) : ExtendedPauliLetter.phaseTwist (h.word i) ((xyWord useY d).word i) =
      ((2 * (z i && d i).toNat : ℕ) : ZMod 4) + ((3 * (g i && d i).toNat : ℕ) : ZMod 4) := by
    cases useY <;> simp [xyWord, ExtendedPauli.xWord, ExtendedPauli.yWord, ExtendedPauliLetter.phaseTwist, z, g]
  have hSumZ : (∑ i : Fin 9, ((2 * (z i && d i).toNat : ℕ) : ZMod 4)) = Z := by
    rw [overlapCentralPhase]
    dsimp only [Z]
    cases dotBits z d <;> rfl
  have hSumG : (∑ i : Fin 9, ((3 * (g i && d i).toNat : ℕ) : ZMod 4)) = 3 * (hammingWeight C : ZMod 4) := by
    rw [← Nat.cast_sum, ← Finset.mul_sum, cvqcPrivate14_weight_overlap_toNat, Nat.cast_mul]
    rfl
  have hSumW : (hammingWeight d : ZMod 4) = (hammingWeight C : ZMod 4) + (hammingWeight D : ZMod 4) := by
    rw [← Nat.cast_add, hammingWeight_overlap_add_remainder]
  change (h * xyWord useY d).phase = h.phase + (hammingWeight (xyRightMask useY g d) : ZMod 4) +
    (if xyRightSign useY g z d then 2 else 0)
  rw [ExtendedPauli.mul_phase]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, hSumZ, hSumG]
  cases useY
  · change h.phase + 0 + (Z + 3 * (hammingWeight C : ZMod 4)) =
      h.phase + (hammingWeight C : ZMod 4) + (if xor (dotBits z d) (dotBits g d) then 2 else 0)
    have hC : 2 * (hammingWeight C : ZMod 4) = if dotBits g d then 2 else 0 := cvqcPrivate14_weightOverlap_double g d
    rw [← cvqcPrivate14_centralSign_add, ← hC]
    change h.phase + 0 + (Z + 3 * (hammingWeight C : ZMod 4)) =
      h.phase + (hammingWeight C : ZMod 4) + (Z + 2 * (hammingWeight C : ZMod 4))
    ring
  · change h.phase + (hammingWeight d : ZMod 4) + (Z + 3 * (hammingWeight C : ZMod 4)) =
      h.phase + (hammingWeight D : ZMod 4) + (if xor (dotBits z d) false then 2 else 0)
    rw [Bool.xor_false, hSumW]
    change h.phase + ((hammingWeight C : ZMod 4) + (hammingWeight D : ZMod 4)) +
      (Z + 3 * (hammingWeight C : ZMod 4)) = h.phase + (hammingWeight D : ZMod 4) + Z
    calc
      _ = h.phase + (hammingWeight D : ZMod 4) + Z + 4 * (hammingWeight C : ZMod 4) := by ring
      _ = _ := by rw [show (4 : ZMod 4) = 0 from by decide, zero_mul, add_zero]

theorem compiledPauliMatrix_rightMul_xyWord {n : ℕ} (B : RoundStep n) (j : Fin 9) (h : ExtendedPauli 9)
    (useY : Bool) (d : Qubits 9) :
    let x := fun i => (h.word i).x
    let g := fun i => (h.word i).g
    let z := fun i => (h.word i).z
    let c := xyRightMask useY g d
    let sign := xyRightSign useY g z d
    compiledPauliMatrix B j (h * xyWord useY d) =
      answerSign sign • (pauliPhasePower B j (h.phase + (hammingWeight c : ZMod 4)) *
        pauliBasisMatrix B X (fun i => xor (x i) (d i)) * pauliBasisMatrix B G g *
        pauliBasisMatrix B Z (fun i => xor (c i) (z i))) := by
  dsimp only
  simp only [compiledPauliMatrix, pauliNormalMatrix, rightMul_xyWord_phase, rightMul_xyWord_word,
    pauliPhasePower_add_even, Matrix.smul_mul, Matrix.mul_assoc]

theorem compiledPauliMatrix_xWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (a : Qubits k) :
    compiledPauliMatrix B j (ExtendedPauli.xWord a) = pauliBasisMatrix B X a := by
  simp [compiledPauliMatrix, pauliNormalMatrix, ExtendedPauli.xWord, pauliPhasePower_zero, pauliBasisMatrix_zero]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalFactorization


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram NativeProgramEncoding HNTest.NativeMeasurement
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem cvqcPrivate15_initEval_bornWeight {r k : ℕ} (E : EvalCircuit) (h : k ≤ E.N) (ψ : JVec k r) :
    bornWeight (initEval E k ψ) = bornWeight ψ := by
  let e := (auxiliaryBasis h).prodMap (Function.Embedding.refl (Qubits r))
  change (∑ p, ‖initEval E k ψ p‖ ^ 2) = _
  have hOnly :
      (∑ p ∈ Finset.univ.map e, ‖initEval E k ψ p‖ ^ 2) =
        ∑ p, ‖initEval E k ψ p‖ ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    have hDirty : ¬ ∀ i : Fin E.N, k ≤ i.val → p.1 i = false := by
      intro hc
      apply hp
      exact Finset.mem_map.mpr ⟨(p.1 ∘ Fin.castLEEmb h, p.2), Finset.mem_univ _,
        Prod.ext (auxiliaryBasis_of_clean h p.1 hc) rfl⟩
    simp [initEval, h, hDirty]
  rw [← hOnly, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  have hPrefix : auxiliaryBasis h p.1 ∘ Fin.castLEEmb h = p.1 := by
    funext i
    exact Steane.replaceBits_inside (Fin.castLEEmb h) (fun _ => false) p.1 i
  change ‖initEval E k ψ (auxiliaryBasis h p.1, p.2)‖ ^ 2 = ‖ψ p‖ ^ 2
  unfold initEval
  rw [dif_pos h, if_pos (auxiliaryBasis_clean h p.1)]
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (congrArg (fun u => ψ (u, p.2)) hPrefix)

private theorem cvqcPrivate15_liftRun_bornWeight {n r : ℕ} (C : Layered n) (φ : JVec n r) :
    bornWeight (liftRun C φ) = bornWeight φ := by
  unfold bornWeight
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  exact runLayered_preserves_born_weight C (fun w => φ (w, y))

private theorem cvqcPrivate15_unitEmbedding_support {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ↪ Y) (φ : X → ℂ) (ψ : Y → ℂ) (hφ : bornWeight φ = 1) (hψ : bornWeight ψ = 1)
    (h : ∀ i, ψ (e i) = φ i) (y : Y) (hy : y ∉ Set.range e) : ψ y = 0 := by
  let image := Finset.univ.map e
  have hSum : (∑ j ∈ image, ‖ψ j‖ ^ 2) = 1 := by
    change (∑ j ∈ Finset.univ.map e, ‖ψ j‖ ^ 2) = 1
    rw [Finset.sum_map]
    simp only [h]
    exact hφ
  by_contra hNonzero
  have hNotMem : y ∉ image := by
    intro hh
    obtain ⟨i, _, hEq⟩ := Finset.mem_map.mp hh
    exact hy ⟨i, hEq⟩
  have hPos : 0 < ‖ψ y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hNonzero) _
  have hLt := Finset.sum_lt_sum_of_subset (Finset.subset_univ image) (Finset.mem_univ y)
    hNotMem hPos (fun z _ _ => sq_nonneg ‖ψ z‖)
  change (∑ j ∈ image, ‖ψ j‖ ^ 2) < bornWeight ψ at hLt
  rw [hSum, hψ] at hLt
  exact (lt_irrefl _ hLt)

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

theorem RoundBounds.eval_off_reference (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (i : Fin E.N) (j : Fin d.source.k) : d.evalInput A E hFit i ≠ d.reference A j := fun h =>
  d.reference_off_eval A j _ h.symm

theorem RoundBounds.eval_off_report (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (i : Fin E.N) (j : Fin d.pipeline.reports) : d.evalInput A E hFit i ≠ d.reportWires A j := by
  intro h
  let L := d.pipeline.layout A
  have hd : dataWire L (Fin.castLEEmb hFit i) = reportWire L j := (d.evalBank A).injective h
  have he := L.dataAgreement (Fin.castLEEmb hFit i)
  have hval := congrArg Fin.val (L.readout.injective (he.symm.trans hd))
  change i.val = d.pipeline.data + j.val at hval
  have hi := i.isLt
  omega

/-- Pad a single ordered Eval report by zeros in the unused slots. -/
def evalReport (E : EvalCircuit) (reports : ℕ) (q : Qubits E.N) : Qubits reports :=
  fun j => ((E.outW[j.val]?).map q).getD false

theorem evalReport_eq (E : EvalCircuit) (reports : ℕ) (h : E.outW.length ≤ reports)
    (q : Qubits E.N) : evalReport E reports q = paddedOutcome h (fun i => q (E.outW.get i)) := by
  funext j
  change ((E.outW[j.val]?).map q).getD false =
    if hj : j.val < E.outW.length then q (E.outW.get ⟨j.val, hj⟩) else false
  by_cases hj : j.val < E.outW.length
  · simp [hj]
  · rw [List.getElem?_eq_none (by omega : E.outW.length ≤ j.val), dif_neg hj]
    rfl

private def cvqcPrivate15_packBasis (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) : Qubits (d.width A) :=
  Steane.replaceBits (d.evalInput A E hFit)
    (Steane.replaceBits (d.reference A)
      (Steane.replaceBits (d.reportWires A) base (evalReport E d.pipeline.reports p.1)) p.2) p.1

@[simp] private theorem cvqcPrivate15_packBasis_eval (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) :
    cvqcPrivate15_packBasis A d E hFit base p ∘ d.evalInput A E hFit = p.1 := by
  funext i
  exact Steane.replaceBits_inside _ _ _ i

@[simp] private theorem cvqcPrivate15_packBasis_ref (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) :
    cvqcPrivate15_packBasis A d E hFit base p ∘ d.reference A = p.2 := by
  funext j
  change cvqcPrivate15_packBasis A d E hFit base p (d.reference A j) = p.2 j
  rw [cvqcPrivate15_packBasis, Steane.replaceBits_outside _ _ _ _
    (fun ⟨i, hi⟩ => d.eval_off_reference A E hFit i j hi), Steane.replaceBits_inside]

@[simp] private theorem cvqcPrivate15_packBasis_report (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) :
    cvqcPrivate15_packBasis A d E hFit base p ∘ d.reportWires A = evalReport E d.pipeline.reports p.1 := by
  funext j
  change cvqcPrivate15_packBasis A d E hFit base p (d.reportWires A j) = _
  rw [cvqcPrivate15_packBasis, Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => d.eval_off_report A E hFit i j hi),
    Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => d.report_off_reference A j i hi.symm),
    Steane.replaceBits_inside]

private theorem cvqcPrivate15_packBasis_spectators (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) :
    d.sameSpectators A E hFit base (cvqcPrivate15_packBasis A d E hFit base p) := by
  intro j hd hf hr
  rw [cvqcPrivate15_packBasis, Steane.replaceBits_outside _ _ _ _ hd, Steane.replaceBits_outside _ _ _ _ hf,
    Steane.replaceBits_outside _ _ _ _ hr]

private def cvqcPrivate15_evalBasis (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) : Qubits E.N × Qubits d.source.k ↪ Qubits (d.width A) where
  toFun := cvqcPrivate15_packBasis A d E hFit base
  inj' p q h := Prod.ext
    (by simpa only [cvqcPrivate15_packBasis_eval] using congrArg (fun y => y ∘ d.evalInput A E hFit) h)
    (by simpa only [cvqcPrivate15_packBasis_ref] using congrArg (fun y => y ∘ d.reference A) h)

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The complete first response is the original Eval vector, with its report
copied to the padded bank and one fixed classical spectator assignment. -/
theorem firstStep_eval_factor (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    let e := d.evalInput A E hFit
    ∃ base : Qubits (d.width A), ∀ x,
      runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x =
        if d.sameSpectators A E hFit base x ∧ x ∘ d.reportWires A = evalReport E d.pipeline.reports (x ∘ e) then
          liftRun E.circ (initEval E d.source.k (sourceEPR d.source.k)) (x ∘ e, x ∘ d.reference A)
        else 0 := by
  let A := M.toTM2ComputableAux
  let P := d.firstStep A
  let e := d.evalInput A E hFit
  let ψ := runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A)))
  let φ := liftRun E.circ (initEval E d.source.k (sourceEPR d.source.k))
  have hψ : bornWeight ψ = 1 := by
    unfold ψ
    rw [show bornWeight (runLayered P.circ _) = bornWeight (loadX P.inW (padEnc packet) (zeroState (d.width A)))
          from runLayered_preserves_born_weight .., bornWeight_loadX, bornWeight_zeroState]
  have hφ : bornWeight φ = 1 := by
    rw [show bornWeight φ = bornWeight (initEval E d.source.k (sourceEPR d.source.k)) from cvqcPrivate15_liftRun_bornWeight ..,
      cvqcPrivate15_initEval_bornWeight E hAux]
    exact sourceEPR_normalized d.source.k
  obtain ⟨ready, hStatic, hAmp⟩ := firstStep_joint_eval_static M d packet hPacket hTime hCap E hFit hAux hG hRaw
  obtain ⟨base, hBase⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra! hh
    have hz : ψ = 0 := funext hh
    simp [hz, bornWeight] at hψ
  have hReady : ready base := by
    by_contra h
    exact hBase ((hAmp base).trans (if_neg (fun hh => h hh.1)))
  let embed := cvqcPrivate15_evalBasis A d E hFit base
  have hEmbed (p : Qubits E.N × Qubits d.source.k) : ψ (embed p) = φ p := by
    let x := cvqcPrivate15_packBasis A d E hFit base p
    have hr : ready x := (hStatic base x (cvqcPrivate15_packBasis_spectators A d E hFit base p)).mp hReady
    have hData : x ∘ e = p.1 := cvqcPrivate15_packBasis_eval A d E hFit base p
    have hRef : x ∘ d.reference A = p.2 := cvqcPrivate15_packBasis_ref A d E hFit base p
    have hw : x ∘ d.reportWires A = evalReport E d.pipeline.reports (x ∘ e) := by
      rw [hData]
      exact cvqcPrivate15_packBasis_report A d E hFit base p
    change ψ x = φ p
    have hEq : ψ x = (if ready x ∧ x ∘ d.reportWires A = evalReport E d.pipeline.reports (x ∘ e) then
      φ (x ∘ e, x ∘ d.reference A) else 0) := hAmp x
    rw [hEq, if_pos ⟨hr, hw⟩, hData, hRef]
  refine ⟨base, fun x => ?_⟩
  change ψ x = if d.sameSpectators A E hFit base x ∧ x ∘ d.reportWires A = _ then _ else 0
  by_cases h : d.sameSpectators A E hFit base x ∧ x ∘ d.reportWires A = evalReport E d.pipeline.reports (x ∘ e)
  · rw [if_pos h]
    exact (hAmp x).trans (if_pos ⟨(hStatic base x h.1).mp hReady, h.2⟩)
  · rw [if_neg h]
    apply cvqcPrivate15_unitEmbedding_support embed φ ψ hφ hψ hEmbed x
    rintro ⟨p, rfl⟩
    apply h
    change d.sameSpectators A E hFit base (cvqcPrivate15_packBasis A d E hFit base p) ∧
      cvqcPrivate15_packBasis A d E hFit base p ∘ d.reportWires A =
        evalReport E d.pipeline.reports (cvqcPrivate15_packBasis A d E hFit base p ∘ e)
    exact ⟨cvqcPrivate15_packBasis_spectators A d E hFit base p,
      by rw [show cvqcPrivate15_packBasis A d E hFit base p ∘ e = p.1 from cvqcPrivate15_packBasis_eval A d E hFit base p, cvqcPrivate15_packBasis_report]⟩

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNExactObservablePairs


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The exact operators of a pair jointly measured by the native probes. -/
structure CommutingObservablePair (p q : Observable 9) : Prop where
  squareP : observableMatrix p * observableMatrix p = 1
  squareQ : observableMatrix q * observableMatrix q = 1
  commute : Commute (observableMatrix p) (observableMatrix q)

def pairProjection (p q : Observable 9) (a b : Bool) : SourceOperator :=
  observableProjector q b * observableProjector p a

theorem pairProjection_hermitian (p q : Observable 9) (h : CommutingObservablePair p q) (a b : Bool) :
    (pairProjection p q a b)ᴴ = pairProjection p q a b := by
  rw [pairProjection, Matrix.conjTranspose_mul, observableProjector_hermitian p a h.squareP,
    observableProjector_hermitian q b h.squareQ]
  exact (observableProjectors_commute p q a b h.commute).eq

theorem pairProjection_eigenP (p q : Observable 9) (h : CommutingObservablePair p q) (a b : Bool) :
    observableMatrix p * pairProjection p q a b = answerSign a • pairProjection p q a b := by
  rw [pairProjection, ← Matrix.mul_assoc, (observable_commute_projector p q b h.commute).eq, Matrix.mul_assoc,
    observableProjector_eigen p a h.squareP, Matrix.mul_smul]

theorem pairProjection_eigenQ (p q : Observable 9) (h : CommutingObservablePair p q) (a b : Bool) :
    observableMatrix q * pairProjection p q a b = answerSign b • pairProjection p q a b := by
  rw [pairProjection, ← Matrix.mul_assoc, observableProjector_eigen q b h.squareQ, Matrix.smul_mul]

theorem pairProjection_eigenProduct (p q : Observable 9) (h : CommutingObservablePair p q) (a b : Bool) :
    (observableMatrix p * observableMatrix q) * pairProjection p q a b =
      answerSign (xor a b) • pairProjection p q a b := by
  rw [Matrix.mul_assoc, pairProjection_eigenQ p q h a b, Matrix.mul_smul, pairProjection_eigenP p q h a b,
    smul_smul, mul_comm (answerSign b), answerSign_xor]

private theorem cvqcPrivate16_pairProjection_conflicting (p q : Observable 9) (h : CommutingObservablePair p q)
    (a b a' b' : Bool) (hDiff : a ≠ a' ∨ b ≠ b') :
    pairProjection p q a b * pairProjection p q a' b' = 0 := by
  rcases hDiff with ha | hb
  · exact matrix_eigen_conflict (observableMatrix p) _ _ a a'
      (adjoint_eigen _ _ a (observable_hermitian_of_square p h.squareP) (pairProjection_hermitian p q h a b)
        (pairProjection_eigenP p q h a b)) (pairProjection_eigenP p q h a' b') ha
  · exact matrix_eigen_conflict (observableMatrix q) _ _ b b'
      (adjoint_eigen _ _ b (observable_hermitian_of_square q h.squareQ) (pairProjection_hermitian p q h a b)
        (pairProjection_eigenQ p q h a b)) (pairProjection_eigenQ p q h a' b') hb

private abbrev cvqcPrivate16_dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

abbrev reportBit (x : Qubits secondBodyWidth) (j : Fin 9) : Bool := x (secondLayout.report j)

theorem take_pair (x : Qubits secondBodyWidth) :
    (bodyReport x).take 2 = [reportBit x 0, reportBit x 1] := by
  change (List.ofFn (x ∘ secondLayout.report)).take 2 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.ofFn_succ, List.take_succ_cons, List.take_zero]
  rfl

theorem take_single (x : Qubits secondBodyWidth) :
    (bodyReport x).take 1 = [reportBit x 0] := by
  change (List.ofFn (x ∘ secondLayout.report)).take 1 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.take_zero]
  rfl

theorem idealSamePairObservables_perfect (p q : Observable 9) (hPair : CommutingObservablePair p q)
    (h : (sameQuestionTrial (.joint [p, q])).WithinFrame) :
    idealSourceTrialScore (sameQuestionTrial (.joint [p, q])) h = 1 := by
  apply idealSameQuestion_of_zero
  intro x y hDiff
  change (bodyReport x).take 2 ≠ (bodyReport y).take 2 at hDiff
  rw [take_pair, take_pair] at hDiff
  have hn : reportBit y 0 ≠ reportBit x 0 ∨ reportBit y 1 ≠ reportBit x 1 := by
    by_contra! he
    exact hDiff (by rw [he.1, he.2])
  let C := questionCircuit secondLayout (.joint [p, q]) (by change 2 ≤ 9; decide)
  let U := nativeSeedMatrix basisBodyFit C
  let P := pairProjection p q (reportBit x 0) (reportBit x 1)
  let Q := pairProjection p q (reportBit y 0) (reportBit y 1)
  change eprOutput _ U U y x = 0
  rw [eprOutput_selected _ U U x y (x ∘ cvqcPrivate16_dataPrefix) (y ∘ cvqcPrivate16_dataPrefix) P Q
    (observableReadoutClean [(0, p), (1, q)] x) (observableReadoutClean [(0, p), (1, q)] y)
    (twoObservable_matrix p q _ x) (twoObservable_matrix p q _ y)]
  rw [show Pᴴ = P from pairProjection_hermitian p q hPair _ _,
    show Q * P = 0 from cvqcPrivate16_pairProjection_conflicting p q hPair _ _ _ _ hn,
    Matrix.zero_apply, mul_zero, ite_self]

/-- Any literal pair/single check whose failing outcomes have conflicting
eigenvalues has perfect completeness on the fixed native EPR responses. -/
theorem idealPairSingle_of_projection (p q r : Observable 9) (hPair : CommutingObservablePair p q)
    (t : Trial 9) (h : t.WithinFrame) (hFirst : t.first = .joint [p, q]) (hSecond : t.second = .small r)
    (hRule : ∀ x y : Qubits secondBodyWidth, t.acceptsReport (bodyReport x) (bodyReport y) = false →
      ∃ b : Bool, b ≠ reportBit y 0 ∧
        observableMatrix r * pairProjection p q (reportBit x 0) (reportBit x 1) =
          answerSign b • pairProjection p q (reportBit x 0) (reportBit x 1)) :
    idealSourceTrialScore t h = 1 := by
  obtain ⟨u, v, rule⟩ := t
  change u = .joint [p, q] at hFirst
  change v = .small r at hSecond
  subst u
  subst v
  let t : Trial 9 := ⟨.joint [p, q], .small r, rule⟩
  let C := questionCircuit secondLayout (.joint [p, q]) (by change 2 ≤ 9; decide)
  let D := questionCircuit secondLayout (.small r) (by change 1 ≤ 9; decide)
  let U := nativeSeedMatrix basisBodyFit C
  let V := nativeSeedMatrix basisBodyFit D
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  unfold idealSourceTrialScore
  rw [← nativePair_mass C D]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U V y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U V y x = 0 := by
      let J := pairProjection p q (reportBit x 0) (reportBit x 1)
      let K := observableProjector r (reportBit y 0)
      obtain ⟨b, hb, hE⟩ := hRule x y (Bool.eq_false_of_not_eq_true hAccept)
      have hNeg : answerSign (reportBit y 0) * answerSign b = -1 := by
        generalize reportBit y 0 = d at hb ⊢
        cases d <;> cases b <;> first | contradiction | norm_num [answerSign]
      rw [eprOutput_selected c U V x y (x ∘ cvqcPrivate16_dataPrefix) (y ∘ cvqcPrivate16_dataPrefix) J K
        (observableReadoutClean [(0, p), (1, q)] x) (observableReadoutClean [(0, r)] y)
        (twoObservable_matrix p q _ x) (smallObservable_matrix r _ y)]
      have h0 : K * Jᴴ = 0 := by
        have hJ : Jᴴ = J := pairProjection_hermitian p q hPair _ _
        have hE' : observableMatrix r * J = answerSign b • J := hE
        change observableProjector r (reportBit y 0) * Jᴴ = _
        rw [hJ, observableProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          hE', smul_smul, hNeg, neg_one_smul, add_neg_cancel, smul_zero]
      rw [h0, Matrix.zero_apply, mul_zero, ite_self]
    simp [hz]

/-- Exchanging the two ideal EPR measurements preserves the same outcome
distribution with the order of the reports exchanged. -/
def flipTrial (t : Trial 9) : Trial 9 := ⟨t.second, t.first, fun a b => t.check b a⟩

theorem flipTrial_acceptsReport (t : Trial 9) (a b : Str) :
    (flipTrial t).acceptsReport b a = t.acceptsReport a b := by
  unfold Trial.acceptsReport Trial.accepts flipTrial
  dsimp only
  by_cases h₁ : t.first.answerBits ≤ a.length <;> simp [h₁]

theorem flipTrial_score (t : Trial 9) (h : t.WithinFrame) :
    idealSourceTrialScore (flipTrial t) ⟨h.2, h.1⟩ = idealSourceTrialScore t h := by
  let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1)
  let V := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hEpr (x y : Qubits secondBodyWidth) : eprOutput c V U x y = star (eprOutput c U V y x) := by
    have hc : star c = c := by simp only [c, star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [eprOutput_apply, eprOutput_apply, star_mul, hc, star_sum]
    rw [mul_comm _ c]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul, star_star]
  change (∑ y : Qubits secondBodyWidth, ∑ x : Qubits secondBodyWidth,
    if (flipTrial t).acceptsReport (bodyReport y) (bodyReport x) then ‖eprOutput c V U x y‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
      if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0
  rw [Finset.sum_comm]
  simp_rw [flipTrial_acceptsReport, hEpr, norm_star]

theorem idealSinglePair_of_projection (p q r : Observable 9) (hPair : CommutingObservablePair p q)
    (t : Trial 9) (h : t.WithinFrame) (hFirst : t.first = .small r) (hSecond : t.second = .joint [p, q])
    (hRule : ∀ x y : Qubits secondBodyWidth, t.acceptsReport (bodyReport y) (bodyReport x) = false →
      ∃ b : Bool, b ≠ reportBit y 0 ∧
        observableMatrix r * pairProjection p q (reportBit x 0) (reportBit x 1) =
          answerSign b • pairProjection p q (reportBit x 0) (reportBit x 1)) :
    idealSourceTrialScore t h = 1 := by
  rw [← flipTrial_score t h]
  apply idealPairSingle_of_projection p q r hPair (flipTrial t) ⟨h.2, h.1⟩ hSecond hFirst
  intro x y hBad
  exact hRule x y (by simpa only [flipTrial_acceptsReport] using hBad)

end

end QSampVerif.HNTest.NativeMeasurement

end


