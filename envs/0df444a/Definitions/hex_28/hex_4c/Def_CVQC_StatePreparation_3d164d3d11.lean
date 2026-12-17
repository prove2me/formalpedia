-- Prove2me | Definitions.hex_28.hex_4c.Def_CVQC_StatePreparation_3d164d3d11
-- name    : CVQC_StatePreparation_3d164d3d11
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T00:05:29.469116+00:00
-- url     : https://prove2.me/theorems/284c08a0-e5aa-5604-a3ad-ad85dd60e5bf
-- title:
--   Hadamard–nonlocality group rigidity and XY generator products
-- statement:
--   - **HNXY Generator Product.** Both mixed exchange relations remain valid with one source Z parity inserted at the right.
--   - **HN Group Rigidity.** The measured parities of all five axes intertwine the signed native dilation with the exact group action, uniformly on every first question.
--   - **HN Native Conditional Algebra.** The measured product reflection implements the exact swap of the conditional blocks whenever its source factor conjugates the two parities.
--   - **HN Source Second Fiber.** Physical suffix positions reserved by the layout for shared references remain unused. The references themselves live in the first bank.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNXYGeneratorProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNXYGeneratorProduct.lean), [Lem_QSampVerif_HNGroupRigidity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNGroupRigidity.lean), [Lem_QSampVerif_HNHonestGroupSubtests](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestGroupSubtests.lean), [Lem_QSampVerif_HNNativeConditionalAlgebra](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeConditionalAlgebra.lean), [Lem_QSampVerif_HNSourceSecondFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceSecondFiber.lean), [Lem_QSampVerif_HNHonestConjugationReadouts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestConjugationReadouts.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNXYGeneratorProduct.lean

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

import Definitions.hex_4d.hex_b9.Def_CVQC_StatePreparation_c577613c51
import Definitions.hex_8a.hex_6a.Def_CVQC_StatePreparation_7b3b920651
import Definitions.hex_a8.hex_ed.Def_CVQC_StatePreparation_4b80dc0de7
import Definitions.hex_32.hex_57.Def_CVQC_StatePreparation_2c6d77c311
import Definitions.hex_12.hex_65.Def_CVQC_StatePreparation_47516077c8
import Definitions.hex_34.hex_14.Def_CVQC_StatePreparation_6dddccbb9b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNXYGeneratorProduct


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def xyExchangeSign (useY : Bool) (g d : Qubits 9) : Bool :=
  if useY then false else dotBits g d

noncomputable def xyExchangeDefect {n : ℕ} (B : RoundStep n) (j : Fin 9)
    (useY : Bool) (g d : Qubits 9) : Matrix (Qubits n) (Qubits n) ℂ :=
  let c := xyRightMask useY g d
  pauliBasisMatrix B G g * pauliBasisMatrix B (xyAxis useY) d -
    answerSign (xyExchangeSign useY g d) • (maskPhase B j c * pauliBasisMatrix B X d *
      pauliBasisMatrix B G g * pauliBasisMatrix B Z c)

private theorem cvqcPrivate1_xyAxis_source (useY : Bool) :
    sourceAxes false (if useY then 1 else 0) = xyAxis useY := by cases useY <;> rfl

/-- Both mixed exchange relations remain valid with one source Z parity
inserted at the right. -/
theorem xyExchange_insert_Z_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (useY : Bool) (g d z : Qubits 9) :
    sourceQuestionError S κ L first prep q (xyExchangeDefect B j useY g d * pauliBasisMatrix B Z z) ≤
      213389547552 * sourceLocalLoss bits ε η + 51444115244 * η := by
  let c := xyRightMask useY g d
  let s := xyExchangeSign useY g d
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  have hMixed : E (xyExchangeDefect B j useY g d) ≤ 106694773760 * δ + 25722057616 * η := by
    obtain ⟨hx, hy⟩ :=
      mixedNormalForms_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
        wire hOut q hFit j g d
    cases useY
    · change E (mixedGXNormalDefect B j g d) ≤ _
      have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
      linarith
    · simpa only [xyExchangeDefect, xyAxis, xyRightMask, xyExchangeSign, if_true, show answerSign false = 1 from rfl,
        one_smul, mixedGYNormalDefect, E, δ] using hy
  have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
    (mixedNormalGateBudget B) (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit
    [(G, g), (xyAxis useY, d)] (maskPhaseFactors j c ++ [(X, d), (G, g), (Z, c)])
    (xor s (productSign c)) [(false, 2, z)] (by
      have hlen := Nat.mul_le_mul_right (parityFactorBudget B) (maskPhaseFactors_length j c)
      unfold mixedNormalGateBudget
      simp only [List.length_cons, List.length_nil, List.length_append, Nat.add_mul]
      omega)
  have hRight : answerSign (xor s (productSign c)) •
      largeParityProduct B (maskPhaseFactors j c ++ [(X, d), (G, g), (Z, c)]) =
      answerSign s • (maskPhase B j c * pauliBasisMatrix B X d * pauliBasisMatrix B G g * pauliBasisMatrix B Z c) := by
    rw [answerSign_xor, ← smul_smul, largeParityProduct_append, ← Matrix.smul_mul, product_maskPhaseFactors]
    simp only [largeParityProduct, Matrix.mul_one, Matrix.mul_assoc]
  dsimp only at h
  rw [hRight] at h
  simp only [List.map_cons, List.map_nil, show TestedParity.factor (false, 2, z) = (Z, z) from rfl,
    largeParityProduct, Matrix.mul_one, List.length_cons, List.length_nil] at h
  change E (xyExchangeDefect B j useY g d * pauliBasisMatrix B Z z) ≤
    (2 : ℝ)^1 * E (xyExchangeDefect B j useY g d) + ((2 : ℝ)^1 - 1) * (32 * δ + 12 * η) at h
  norm_num at h
  change E (xyExchangeDefect B j useY g d * pauliBasisMatrix B Z z) ≤ 213389547552 * δ + 51444115244 * η
  linarith

/-- Move the X prefix past a phase power before merging the two X masks,
with the three actual following parities retained on the right. -/
theorem maskPhase_X_suffix_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedNormalGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (x a d g z : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let Xx := pauliBasisMatrix B X x
    let P := maskPhase B j a
    let V := pauliBasisMatrix B X d * (pauliBasisMatrix B G g * pauliBasisMatrix B Z z)
    E ((Xx * P - P * Xx) * V) ≤ 9509088 * sourceLocalLoss bits ε η + 1327700 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let Xx := pauliBasisMatrix B X x
  let V := pauliBasisMatrix B X d * (pauliBasisMatrix B G g * pauliBasisMatrix B Z z)
  let Δ := pauliPhaseOperator B j
  let R := Xx * Δ - Δ * Xx
  change E ((Xx * maskPhase B j a - maskPhase B j a * Xx) * V) ≤ 9509088 * δ + 1327700 * η
  rw [maskPhase_expand]
  by_cases hOdd : dotBits a a
  · simp only [hOdd, if_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [show E (answerSign (productSign a) • (R * V)) = E (R * V) from
      sourceQuestionError_sign S κ L first prep q _ _]
    have hR : E R ≤ 1188608 * δ + 165952 * η :=
      phaseTriple_commutation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        (hHide.mono (phaseTransferGateBudget_le_mixedNormal B)) wire hOut q hFit false (coordinateMask j) x 2
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
      (mixedNormalGateBudget B) hHide wire hOut q hFit
      ([(X, x)] ++ anchorFactors j) (anchorFactors j ++ [(X, x)]) false
      [(false, 0, d), (true, 2, g), (false, 2, z)] (by
        change 14 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
        omega)
    dsimp only at h
    simp only [largeParityProduct_append, product_anchorFactors, largeParityProduct, Matrix.mul_one,
      List.map_cons, List.map_nil, show TestedParity.factor (false, 0, d) = (X, d) from rfl,
      show TestedParity.factor (true, 2, g) = (G, g) from rfl, show TestedParity.factor (false, 2, z) = (Z, z) from rfl,
      show answerSign false = 1 from rfl, one_smul, List.length_cons, List.length_nil] at h
    change E (R * V) ≤ (2 : ℝ)^3 * E R + ((2 : ℝ)^3 - 1) * (32 * δ + 12 * η) at h
    norm_num at h
    linarith
  · simp only [Bool.not_eq_true] at hOdd
    simp only [hOdd, Bool.false_eq_true, if_false, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, sub_self, Matrix.zero_mul]
    have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
    rw [hZero]
    positivity

private theorem cvqcPrivate1_sourceQuestionError_sum_five_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (A B C D F : Matrix (Qubits n) (Qubits n) ℂ) :
    let E := sourceQuestionError S κ L first prep q
    E ((A + B) + ((C + D) + F)) ≤ 8 * (E A + E B + E C + E D + E F) := by
  let E := sourceQuestionError S κ L first prep q
  have h (P Q : Matrix (Qubits n) (Qubits n) ℂ) : E (P + Q) ≤ 2 * E P + 2 * E Q :=
    sourceQuestionError_add_le S κ L first prep q P Q
  have hn (P : Matrix (Qubits n) (Qubits n) ℂ) : 0 ≤ E P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change E ((A + B) + ((C + D) + F)) ≤ 8 * (E A + E B + E C + E D + E F)
  linarith only [h (A + B) ((C + D) + F), h A B, h (C + D) F, h C D, hn A, hn B, hn F]

set_option maxHeartbeats 1100000 in
/-- Lemma 4.20's X and Y right-generator estimates for the actual native
normal-form representation, pointwise over the group and all framed questions. -/
theorem compiledPauliMatrix_mul_xyWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (h : ExtendedPauli 9) (useY : Bool) (d : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j h * compiledPauliMatrix B j (xyWord useY d) -
        compiledPauliMatrix B j (h * xyWord useY d)) ≤
      1707237612032 * sourceLocalLoss bits ε η + 411569846432 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let x := fun i => (h.word i).x
  let g := fun i => (h.word i).g
  let z := fun i => (h.word i).z
  let c := xyRightMask useY g d
  let x' := fun i => xor (x i) (d i)
  let z' := fun i => xor (c i) (z i)
  let p := dotBits z d
  let r := xyExchangeSign useY g d
  let t := xyRightSign useY g z d
  let P := pauliPhasePower B j h.phase
  let C := maskPhase B j c
  let A := pauliPhasePower B j (h.phase + (hammingWeight c : ZMod 4))
  let Xx := pauliBasisMatrix B X x
  let Xd := pauliBasisMatrix B X d
  let X' := pauliBasisMatrix B X x'
  let Gg := pauliBasisMatrix B G g
  let Zz := pauliBasisMatrix B Z z
  let Zc := pauliBasisMatrix B Z c
  let Z' := pauliBasisMatrix B Z z'
  let W := pauliBasisMatrix B (xyAxis useY) d
  let M := compiledPauliMatrix B j h
  let N := compiledPauliMatrix B j (xyWord useY d)
  let R := xyExchangeDefect B j useY g d
  let u₀ := M * (N - W)
  let u₁ := P * (Xx * (Gg * (Zz * W - answerSign p • (W * Zz))))
  let u₂ := answerSign p • (P * (Xx * (R * Zz)))
  let u₃ := answerSign t • (P * ((Xx * C - C * Xx) * (Xd * (Gg * Z'))))
  let u₄ := answerSign t • ((P * C - A) * (X' * (Gg * Z')))
  have hTarget : compiledPauliMatrix B j (h * xyWord useY d) = answerSign t • (A * (X' * (Gg * Z'))) := by
    rw [compiledPauliMatrix_rightMul_xyWord]
    simp only [Matrix.mul_assoc, t, A, X', Gg, Z', x', z', c, g, x, z]
  have hEq : M * N - compiledPauliMatrix B j (h * xyWord useY d) =
      (u₀ + u₁) + ((u₂ + u₃) + u₄) := by
    have hM : M = P * (Xx * (Gg * Zz)) := by
      simp only [M, compiledPauliMatrix, pauliNormalMatrix, Matrix.mul_assoc, P, Xx, Gg, Zz, x, g, z]
    have hZ : Zc * Zz = Z' := pauliBasisMatrix_xor B Z c z
    have hX : Xx * Xd = X' := pauliBasisMatrix_xor B X x d
    have ht : answerSign t = answerSign p * answerSign r := answerSign_xor p r
    have hXN : Xx * (Xd * (Gg * Z')) = X' * (Gg * Z') := by
      rw [← Matrix.mul_assoc, hX]
    have hR : R = Gg * W - answerSign r • (C * Xd * Gg * Zc) := rfl
    rw [hTarget]
    simp only [u₀, u₁, u₂, u₃, u₄, hR, hM, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, Matrix.mul_assoc]
    rw [hZ, hXN, ht]
    abel
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hP (D : Matrix (Qubits n) (Qubits n) ℂ) : E (P * D) = E D :=
    sourceQuestionError_left_iso S κ L first prep q P D (pauliPhasePower_isometry _ _ _)
  have hX (D : Matrix (Qubits n) (Qubits n) ℂ) : E (Xx * D) = E D :=
    sourceQuestionError_left_iso S κ L first prep q Xx D (pauliBasisMatrix_isometry _ _ _)
  have hG (D : Matrix (Qubits n) (Qubits n) ℂ) : E (Gg * D) = E D :=
    sourceQuestionError_left_iso S κ L first prep q Gg D (pauliBasisMatrix_isometry _ _ _)
  have hSign (b : Bool) (D : Matrix (Qubits n) (Qubits n) ℂ) : E (answerSign b • D) = E D :=
    sourceQuestionError_sign S κ L first prep q D b
  have h₀ : E u₀ ≤ 169888 * δ + 23712 * η := by
    change sourceQuestionError S κ L first prep q (M * (N - W)) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _ (compiledPauliMatrix_isometry _ _ _)]
    cases useY
    · change sourceQuestionError S κ L first prep q (compiledPauliMatrix B j (ExtendedPauli.xWord d) -
          pauliBasisMatrix B X d) ≤ _
      rw [compiledPauliMatrix_xWord, sub_self]
      have hz : sourceQuestionError S κ L first prep q (0 : Matrix (Qubits n) (Qubits n) ℂ) = 0 := by
        simp [sourceQuestionError, bornWeight]
      rw [hz]
      positivity
    · exact compiledPauliMatrix_yWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        (hHide.mono ((phaseGateBudget_le_transfer B).trans
          ((phaseTransferGateBudget_le_mixedNormal B).trans (mixedNormalGateBudget_le_groupProduct B))))
        wire hOut q hFit j d
  have h₁ : E u₁ ≤ 42432 * δ + 5920 * η := by
    dsimp only [u₁]
    rw [hP, hX, hG]
    have hBudget := (largeParityGateBudget_le_transfer B hOut).trans
      ((phaseTransferGateBudget_le_mixedNormal B).trans (mixedNormalGateBudget_le_groupProduct B))
    have hNe : (if useY then 1 else 0 : Fin 3) ≠ 2 := by cases useY <;> decide
    have hRel := largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono hBudget) wire hOut q hFit false 2 (if useY then 1 else 0) hNe z d
    rw [cvqcPrivate1_xyAxis_source] at hRel
    exact hRel
  have h₂ : E u₂ ≤ 213389547552 * δ + 51444115244 * η := by
    dsimp only [u₂]
    rw [hSign, hP, hX]
    exact xyExchange_insert_Z_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
      wire hOut q hFit j useY g d z
  have h₃ : E u₃ ≤ 9509088 * δ + 1327700 * η := by
    dsimp only [u₃]
    rw [hSign, hP]
    exact maskPhase_X_suffix_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit j x c d g z'
  have h₄ : E u₄ ≤ 5432544 * δ + 758228 * η := by
    dsimp only [u₄]
    rw [hSign]
    have hCarry := pauliPhasePower_mul_suffix_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (mixedNormalGateBudget B) (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit
      j h.phase (hammingWeight c) [(false, 0, x'), (true, 2, g), (false, 2, z')] (by
        change 12 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
        omega)
    dsimp only at hCarry
    simp only [List.map_cons, List.map_nil, show TestedParity.factor (false, 0, x') = (X, x') from rfl,
      show TestedParity.factor (true, 2, g) = (G, g) from rfl, show TestedParity.factor (false, 2, z') = (Z, z') from rfl,
      largeParityProduct, Matrix.mul_one, List.length_cons, List.length_nil] at hCarry
    change E ((P * C - A) * (X' * (Gg * Z'))) ≤
      (2 : ℝ)^3 * (679040 * δ + 94768 * η) + ((2 : ℝ)^3 - 1) * (32 * δ + 12 * η) at hCarry
    norm_num at hCarry
    linarith
  have hSum : E ((u₀ + u₁) + ((u₂ + u₃) + u₄)) ≤ 8 * (E u₀ + E u₁ + E u₂ + E u₃ + E u₄) :=
    cvqcPrivate1_sourceQuestionError_sum_five_le S κ L first prep q u₀ u₁ u₂ u₃ u₄
  change E (M * N - compiledPauliMatrix B j (h * xyWord useY d)) ≤ 1707237612032 * δ + 411569846432 * η
  rw [hEq]
  linarith

theorem compiledPauliMatrix_mul_xWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (h : ExtendedPauli 9) (d : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j h * compiledPauliMatrix B j (ExtendedPauli.xWord d) -
        compiledPauliMatrix B j (h * ExtendedPauli.xWord d)) ≤
      1707237612032 * sourceLocalLoss bits ε η + 411569846432 * η :=
  compiledPauliMatrix_mul_xyWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j h false d

theorem compiledPauliMatrix_mul_yWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (h : ExtendedPauli 9) (d : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j h * compiledPauliMatrix B j (ExtendedPauli.yWord d) -
        compiledPauliMatrix B j (h * ExtendedPauli.yWord d)) ≤
      1707237612032 * sourceLocalLoss bits ε η + 411569846432 * η :=
  compiledPauliMatrix_mul_xyWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j h true d

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNGroupRigidity


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def pauliAxisWord (W : Axis) (a : Qubits 9) : ExtendedPauli 9 :=
  ![xWord a, yWord a, zWord a, fWord a, gWord a] W

def rigidityGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  groupProductGateBudget B + conjugationGateBudget B + 16 * parityFactorBudget B + 6

theorem axisWord_multiplication_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (W : Axis) (a : Qubits 9) :
    let f := compiledPauliMatrix B j
    let w := pauliAxisWord W a
    sourceQuestionError S κ L first prep q (f g * f w - f (g * w)) ≤
      3000000000000 * sourceLocalLoss bits ε η + 750000000000 * η := by
  let δ := sourceLocalLoss bits ε η
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hGate : conjugationGateBudget B + 16 * parityFactorBudget B + 6 ≤ rigidityGateBudget B := by
    unfold rigidityGateBudget
    omega
  have hGroup : groupProductGateBudget B ≤ rigidityGateBudget B := by unfold rigidityGateBudget; omega
  have hLarge : largeParityGateBudget B ≤ rigidityGateBudget B := by
    unfold rigidityGateBudget conjugationGateBudget
    omega
  have hW : W = 0 ∨ W = 1 ∨ W = 2 ∨ W = 3 ∨ W = 4 := by revert W; decide
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · have h := compiledPauliMatrix_mul_xWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono hGroup) hComb wire hOut q hFit j g a
    change _ ≤ 1707237612032 * δ + 411569846432 * η at h
    exact h.trans (by change _ ≤ 3000000000000 * δ + 750000000000 * η; linarith only [hδ, hη])
  · have h := compiledPauliMatrix_mul_yWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono hGroup) hComb wire hOut q hFit j g a
    change _ ≤ 1707237612032 * δ + 411569846432 * η at h
    exact h.trans (by change _ ≤ 3000000000000 * δ + 750000000000 * η; linarith only [hδ, hη])
  · change sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j g * compiledPauliMatrix B j (zWord a) - compiledPauliMatrix B j (g * zWord a)) ≤
        3000000000000 * δ + 750000000000 * η
    rw [compiledPauliMatrix_mul_zWord, sub_self]
    have hZero : sourceQuestionError S κ L first prep q 0 = 0 := by simp [sourceQuestionError, bornWeight]
    rw [hZero]
    positivity
  · have h := compiledPauliMatrix_mul_fWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (rigidityGateBudget B) hGate hHide hComb wire hOut q hFit j g a
    dsimp only at h
    change _ ≤ 448 * (6624264832 * δ + 1599121264 * η) + 400 * (32 * δ + 12 * η) + 11204672 * δ + 1563864 * η at h
    exact h.trans (by change _ ≤ 3000000000000 * δ + 750000000000 * η; linarith only [hδ, hη])
  · have h := compiledPauliMatrix_mul_gWord_of_score S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono hLarge) wire hOut q hFit j g a
    change _ ≤ 42432 * δ + 5920 * η at h
    exact h.trans (by change _ ≤ 3000000000000 * δ + 750000000000 * η; linarith only [hδ, hη])

theorem axisWord_approximation_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (W : Axis) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q (compiledPauliMatrix B j (pauliAxisWord W a) - pauliBasisMatrix B W a) ≤
      5000000000 * sourceLocalLoss bits ε η + 1100000000 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hConj : conjugationGateBudget B ≤ rigidityGateBudget B := by unfold rigidityGateBudget; omega
  have hPhase : phaseTransferGateBudget B ≤ rigidityGateBudget B := by unfold rigidityGateBudget phaseTransferGateBudget; omega
  have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
  have hz : E 0 ≤ 5000000000 * δ + 1100000000 * η := by rw [hZero]; positivity
  have hW : W = 0 ∨ W = 1 ∨ W = 2 ∨ W = 3 ∨ W = 4 := by revert W; decide
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · change E (compiledPauliMatrix B j (xWord a) - pauliBasisMatrix B X a) ≤ _
    rw [compiledPauliMatrix_xWord, sub_self]
    exact hz
  · have h := compiledPauliMatrix_yWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono ((phaseGateBudget_le_transfer B).trans hPhase)) wire hOut q hFit j a
    change _ ≤ 169888 * δ + 23712 * η at h
    exact h.trans (by change _ ≤ 5000000000 * δ + 1100000000 * η; linarith only [hδ, hη])
  · change E (compiledPauliMatrix B j (zWord a) - pauliBasisMatrix B Z a) ≤ _
    rw [compiledPauliMatrix_zWord, sub_self]
    exact hz
  · have h := measuredFWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (rigidityGateBudget B) hConj hPhase hHide hComb wire hOut q hFit j a
    change _ ≤ 4413346816 * δ + 1065685768 * η at h
    exact h.trans (by change _ ≤ 5000000000 * δ + 1100000000 * η; linarith only [hδ, hη])
  · change E (compiledPauliMatrix B j (gWord a) - pauliBasisMatrix B G a) ≤ _
    rw [compiledPauliMatrix_gWord, sub_self]
    exact hz

/-- The measured parities of all five axes intertwine the signed native
dilation with the exact group action, uniformly on every first question. -/
theorem sourcePureParity_rigidity_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (W : Axis) (a : Qubits 9) :
    let V := sourceSignedDilation B j
    refMass (sourceQuestionDensity S κ L first prep q)
      (V *ₘ pauliBasisMatrix B W a - minusSectorAction (pauliAxisWord W a) *ₘ V) ≤
      6010000000000 * sourceLocalLoss bits ε η + 1502200000000 * η := by
  have h := sourceSignedDilation_measured_intertwining_le S κ L first B prep q j (pauliAxisWord W a) (pauliBasisMatrix B W a)
    (3000000000000 * sourceLocalLoss bits ε η + 750000000000 * η)
    (5000000000 * sourceLocalLoss bits ε η + 1100000000 * η)
    (fun g => axisWord_multiplication_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q hFit j g W a)
    (axisWord_approximation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q hFit j W a)
  dsimp only at h ⊢
  exact h.trans (le_of_eq (by ring))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestGroupSubtests


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate3_evenMask_even {n : ℕ} (v : Qubits n) : Even (hammingWeight (evenMask v)) := by
  have hv : dotBits (evenMask v) (evenMask v) = false := by
    change (∑ i : Fin (n + 1), (evenMask v i && evenMask v i)) = false
    rw [Fin.sum_univ_castSucc]
    simp [evenMask, dotBits, Bool.and_self]
    cases (∑ i, v i) <;> decide
  have hWeight := dotBits_self_toNat (evenMask v)
  rw [hv] at hWeight
  exact Nat.even_iff.mpr hWeight.symm

theorem idealProductRelation_wrapper_perfect (z x y : Axis) (m : Qubits 9) (single second consistent marginal : Bool)
    (h : (wrapConsistency (productRelation z x y m single second) consistent marginal).WithinFrame)
    (hProd : parityWithAux (.pure z) m * parityWithAux (.pure x) m =
      answerSign ((hammingWeight m / 2) % 2 == 1) • parityWithAux (.pure y) m) :
    idealSourceTrialScore (wrapConsistency (productRelation z x y m single second) consistent marginal) h = 1 := by
  cases consistent
  · exact idealProductRelation_perfect z x y m single second h hProd
  · cases marginal
    · have hComm := parityWithAux_commute_of_product (.pure z, m) (.pure x, m) (.pure y, m) _ hProd
      cases single
      · exact idealSameJointParity_perfect (.pure z, m) (.pure x, m) h hComm
      · exact idealSameJointParity_perfect (.pure z, m) (.pure x, m) h hComm
    · cases single
      · exact idealEqualBasis_perfect (.pure y) h
      · exact idealEqualBasis_perfect (.pure (if second then x else z)) h

theorem idealCommutationRelation_smallLarge (w : Fin 3 → Axis) (c : SourceTestCoins)
    (hBit : c.relationBit = false) (h : (commutationRelation w c).WithinFrame) :
    idealSourceTrialScore (commutationRelation w c) h = 1 := by
  have he : commutationRelation w c =
      wrapConsistency (smallLarge (.pure (w c.ax₁)) c.mask) c.consistent c.secondMarginal := by
    simp [commutationRelation, hBit]
    rfl
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (idealSmallLarge_wrapper_perfect (.pure (w c.ax₁)) c.mask c.consistent c.secondMarginal) he.symm h

theorem idealCommutationRelation_commute (g : Bool) (c : SourceTestCoins)
    (hBit : c.relationBit = true) (hDot : dotBits c.mask c.otherMask = false)
    (h : (commutationRelation (sourceAxes g) c).WithinFrame) :
    idealSourceTrialScore (commutationRelation (sourceAxes g) c) h = 1 := by
  let p : ParityLabel 9 := (.pure (sourceAxes g c.ax₁), c.mask)
  let q (j : Fin 3) : ParityLabel 9 := (.pure (sourceAxes g j), c.otherMask)
  have hSelected : ∃ j : Fin 3, j ≠ c.ax₁ ∧ commutationRelation (sourceAxes g) c =
      wrapConsistency (commutation (.parity p) (.parity (q j)) c.commutation.takeSecond)
        c.commutation.consistent c.commutation.secondMarginal := by
    refine ⟨_, distinctIndex_ne c.ax₁ c.ax₂, ?_⟩
    simp [commutationRelation, hBit, hDot]
    rfl
  obtain ⟨j, hj, hTrial⟩ := hSelected
  have hSwap := parityMatrix_group_swap g c.ax₁ j hj.symm c.mask c.otherMask
  dsimp only at hSwap
  rw [hDot] at hSwap
  have hComm : parityWithAux p.1 p.2 * parityWithAux (q j).1 (q j).2 =
      parityWithAux (q j).1 (q j).2 * parityWithAux p.1 p.2 := by
    have hLift := parityWithAux_swap p (q j) (answerSign false) hSwap
    simpa only [answerSign, Bool.false_eq_true, if_false, one_smul] using hLift
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (fun ht => idealCommutationParity_wrapper_perfect p (q j) c.commutation.takeSecond
      c.commutation.consistent c.commutation.secondMarginal ht hComm) hTrial.symm h

theorem idealCliffordConjugation_smallLarge (c : SourceTestCoins) (hItem : c.conjugationItem = 1)
    (h : (cliffordConjugation c).WithinFrame) :
    idealSourceTrialScore (cliffordConjugation c) h = 1 := by
  let basis : Fin 5 → Basis 9 := ![.mixed (mixedFromBits X Y c.mask), .pure X, .pure Y, .pure G, .pure F]
  have he : cliffordConjugation c =
      wrapConsistency (smallLarge (basis c.pureAxis) c.otherMask) c.consistent c.secondMarginal := by
    simp [cliffordConjugation, hItem]
    rfl
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (idealSmallLarge_wrapper_perfect (basis c.pureAxis) c.otherMask c.consistent c.secondMarginal) he.symm h

theorem idealCliffordConjugation_mixedBasis (c : SourceTestCoins) (hItem : c.conjugationItem = 2)
    (h : (cliffordConjugation c).WithinFrame) :
    idealSourceTrialScore (cliffordConjugation c) h = 1 := by
  let w := if c.selectBit then Y else X
  let ww := mixedFromBits X Y c.mixedXY
  have he : cliffordConjugation c =
      wrapConsistency (mixedBasis w ww) c.consistent c.secondMarginal := by
    simp [cliffordConjugation, hItem]
    rfl
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (idealMixedBasis_wrapper_perfect w ww c.consistent c.secondMarginal) he.symm h

theorem idealCliffordGroup_XZProduct (c : SourceTestCoins) (hItem : c.groupItem = 2)
    (h : (cliffordGroup c).WithinFrame) :
    idealSourceTrialScore (cliffordGroup c) h = 1 := by
  let m := evenMask c.evenSeed
  have he : cliffordGroup c =
      wrapConsistency (productRelation X Z Y m c.relationBit c.selectBit) c.consistent c.secondMarginal := by
    simp [cliffordGroup, hItem]
    rfl
  have hProd := parityWithAux_product (.pure X, m) (.pure Z, m) (.pure Y, m) _
    (parityMatrix_xz_even m (cvqcPrivate3_evenMask_even c.evenSeed))
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (fun ht => idealProductRelation_wrapper_perfect X Z Y m c.relationBit c.selectBit c.consistent c.secondMarginal ht hProd)
    he.symm h

theorem idealCliffordGroup_GZProduct (c : SourceTestCoins) (hItem : c.groupItem = 3)
    (h : (cliffordGroup c).WithinFrame) :
    idealSourceTrialScore (cliffordGroup c) h = 1 := by
  let m := evenMask c.evenSeed
  have he : cliffordGroup c =
      wrapConsistency (productRelation G Z F m c.relationBit c.selectBit) c.consistent c.secondMarginal := by
    simp [cliffordGroup, hItem]
    rfl
  have hProd := parityWithAux_product (.pure G, m) (.pure Z, m) (.pure F, m) _
    (parityMatrix_gz_even m (cvqcPrivate3_evenMask_even c.evenSeed))
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (fun ht => idealProductRelation_wrapper_perfect G Z F m c.relationBit c.selectBit c.consistent c.secondMarginal ht hProd)
    he.symm h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeConditionalAlgebra


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

def flagSector (s : Bool) : SourceOperator :=
  Matrix.diagonal fun x => if x conditionalFlag = s then 1 else 0

theorem sourceAuxZ_eq_diagonal (i : Fin 11) :
    sourceAuxZ i = Matrix.diagonal (fun x : Qubits 11 => answerSign (x i)) := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [sourceAuxZ_mulVec, Matrix.mulVec_diagonal]

theorem observableProjector_flagZ (s : Bool) :
    observableProjector (.small .auxiliaryZ) s = flagSector s := by
  rw [observableProjector, observableMatrix_flagZ, sourceAuxZ_eq_diagonal]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, flagSector]
  by_cases h : x = y
  · subst y
    cases s <;> cases x conditionalFlag <;> norm_num [answerSign]
  · simp [h]

theorem flagSector_sum : flagSector false + flagSector true = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    cases hbit : x conditionalFlag <;> simp [flagSector, hbit]
  · simp [flagSector, h]

theorem flagSector_product (s t : Bool) :
    flagSector s * flagSector t = if s = t then flagSector s else 0 := by
  unfold flagSector
  rw [Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    cases s <;> cases t <;> cases x conditionalFlag <;> norm_num [Matrix.diagonal_apply]
  · by_cases hst : s = t <;> simp [h, hst]

theorem flagSector_commutes_parity (s : Bool) (p : ParityLabel 9) :
    Commute (parityWithAux p.1 p.2) (flagSector s) := by
  show parityWithAux p.1 p.2 * flagSector s = flagSector s * parityWithAux p.1 p.2
  unfold flagSector
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : x conditionalFlag = y conditionalFlag
  · rw [h, mul_comm]
  · simp only [parityWithAux_aux_ne p.1 p.2 x y conditionalFlag (by decide) h, zero_mul, mul_zero]

theorem flagX_interchanges_sector (s : Bool) :
    sourceAuxX conditionalFlag * flagSector s = flagSector (!s) * sourceAuxX conditionalFlag := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxX_mulVec, flagSector, flagSector,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, sourceAuxX_mulVec]
  rw [Function.update_self]
  cases s <;> cases x conditionalFlag <;> simp

theorem conditionalParity_eq_blocks (a b : ParityLabel 9) :
    conditionalParity a b = flagSector false * parityWithAux a.1 a.2 + flagSector true * parityWithAux b.1 b.2 := by
  ext x y
  unfold conditionalParity flagSector
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul]
  cases x conditionalFlag <;> simp

private theorem cvqcPrivate4_sectorParity_product (p q : ParityLabel 9) (s t : Bool) :
    (flagSector s * parityWithAux p.1 p.2) * (flagSector t * parityWithAux q.1 q.2) =
      if s = t then flagSector s * (parityWithAux p.1 p.2 * parityWithAux q.1 q.2) else 0 := by
  calc
    _ = flagSector s * (parityWithAux p.1 p.2 * flagSector t) * parityWithAux q.1 q.2 := by noncomm_ring
    _ = flagSector s * (flagSector t * parityWithAux p.1 p.2) * parityWithAux q.1 q.2 := by
      rw [(flagSector_commutes_parity t p).eq]
    _ = (flagSector s * flagSector t) * (parityWithAux p.1 p.2 * parityWithAux q.1 q.2) := by noncomm_ring
    _ = _ := by rw [flagSector_product]; split <;> simp_all

theorem conditionalParity_square (a b : ParityLabel 9) : conditionalParity a b * conditionalParity a b = 1 := by
  rw [conditionalParity_eq_blocks, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  simp only [cvqcPrivate4_sectorParity_product, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false,
    parityWithAux_square, Matrix.mul_one, zero_add, add_zero, flagSector_sum]

theorem productX_square (p : ParityLabel 9) :
    observableMatrix (.small (.productX p)) * observableMatrix (.small (.productX p)) = 1 := by
  let P := parityWithAux p.1 p.2
  let X := sourceAuxX conditionalFlag
  rw [observableMatrix_productX]
  change (P * X) * (P * X) = 1
  calc
    _ = P * (X * P) * X := by noncomm_ring
    _ = P * (P * X) * X := by rw [(parityWithAux_commutes_X p conditionalFlag (by decide)).symm.eq]
    _ = (P * P) * (X * X) := by noncomm_ring
    _ = _ := by rw [show P * P = 1 from parityWithAux_square p.1 p.2,
      show X * X = 1 from sourceAuxX_square conditionalFlag, Matrix.one_mul]

theorem observableSmall_square (p : Small 9) :
    observableMatrix (.small p) * observableMatrix (.small p) = 1 := by
  cases p with
  | parity a => rw [observableMatrix_parity, parityWithAux_square]
  | auxiliaryX => rw [observableMatrix_flagX, sourceAuxX_square]
  | auxiliaryZ => rw [observableMatrix_flagZ, sourceAuxZ_square]
  | productX a => exact productX_square a
  | conjugate a b => rw [observableMatrix_conditional, conditionalParity_square]

theorem conditionalParity_chooses (a b : ParityLabel 9) (s : Bool) :
    conditionalParity a b * flagSector s =
      parityWithAux (if s then b else a).1 (if s then b else a).2 * flagSector s := by
  rw [conditionalParity_eq_blocks, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    (flagSector_commutes_parity s a).eq, (flagSector_commutes_parity s b).eq,
    ← Matrix.mul_assoc (flagSector false), ← Matrix.mul_assoc (flagSector true), flagSector_product, flagSector_product]
  cases s
  · simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, if_false, Matrix.zero_mul, add_zero]
    exact (flagSector_commutes_parity false a).symm.eq
  · simp only [ite_true, Bool.false_eq_true, if_false, Matrix.zero_mul, zero_add]
    exact (flagSector_commutes_parity true b).symm.eq

private theorem cvqcPrivate4_flipProduct_sector (p d : ParityLabel 9) (s : Bool) :
    (parityWithAux p.1 p.2 * sourceAuxX conditionalFlag) * (flagSector s * parityWithAux d.1 d.2) =
      flagSector (!s) * (parityWithAux p.1 p.2 * parityWithAux d.1 d.2) * sourceAuxX conditionalFlag := by
  let P := parityWithAux p.1 p.2
  let D := parityWithAux d.1 d.2
  let X := sourceAuxX conditionalFlag
  change (P * X) * (flagSector s * D) = _
  calc
    _ = P * (X * flagSector s) * D := by noncomm_ring
    _ = P * (flagSector (!s) * X) * D := by rw [show X * flagSector s = _ from flagX_interchanges_sector s]
    _ = (P * flagSector (!s)) * (X * D) := by noncomm_ring
    _ = (flagSector (!s) * P) * (D * X) := by
      rw [show P * flagSector (!s) = _ from (flagSector_commutes_parity (!s) p).eq,
        show X * D = _ from (parityWithAux_commutes_X d conditionalFlag (by decide)).symm.eq]
    _ = _ := by noncomm_ring

/-- The measured product reflection implements the exact swap of the
conditional blocks whenever its source factor conjugates the two parities. -/
theorem productX_commutes_conditional (a b r : ParityLabel 9)
    (hab : parityWithAux r.1 r.2 * parityWithAux a.1 a.2 * parityWithAux r.1 r.2 = parityWithAux b.1 b.2) :
    Commute (observableMatrix (.small (.productX r))) (observableMatrix (.small (.conjugate a b))) := by
  have hSq := parityWithAux_square r.1 r.2
  have hAB : parityWithAux r.1 r.2 * parityWithAux a.1 a.2 = parityWithAux b.1 b.2 * parityWithAux r.1 r.2 := by
    rw [← hab]
    rw [Matrix.mul_assoc (parityWithAux r.1 r.2 * parityWithAux a.1 a.2), hSq, Matrix.mul_one]
  have hBA : parityWithAux r.1 r.2 * parityWithAux b.1 b.2 = parityWithAux a.1 a.2 * parityWithAux r.1 r.2 := by
    rw [← hab, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSq, Matrix.one_mul]
  show observableMatrix (.small (.productX r)) * observableMatrix (.small (.conjugate a b)) =
    observableMatrix (.small (.conjugate a b)) * observableMatrix (.small (.productX r))
  rw [observableMatrix_productX, observableMatrix_conditional, conditionalParity_eq_blocks, Matrix.mul_add,
    cvqcPrivate4_flipProduct_sector r a false, cvqcPrivate4_flipProduct_sector r b true, hAB, hBA, Matrix.add_mul]
  simp only [Bool.not_false, Bool.not_true]
  noncomm_ring

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceSecondFiber


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeFiniteChoice
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev sourceReferenceSlot (capacity : ℕ) (i : Fin (secondCoreWidth capacity)) : Prop :=
  questionWires capacity ≤ i.val ∧ i.val < questionWires capacity + 11

/-- Physical suffix positions reserved by the layout for shared references
remain unused. The references themselves live in the first bank. -/
def secondUnusedSuffix (d : RoundBounds) (capacity : ℕ) (x : Qubits (scheduleWidth A d capacity)) : Prop :=
  ∀ i : Fin (secondCoreWidth capacity), sourceReferenceSlot capacity i → x (Fin.natAdd (d.width A) i) = false

def secondReferenceWire (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11) :
    Fin d.source.k ↪ Fin (secondCoreWidth capacity) :=
  (Fin.castLEEmb (show d.source.k ≤ secondBodyWidth by change d.source.k ≤ 22; omega)).trans
    (bodyWire secondBodyWidth (questionWires capacity))

theorem secondBank_full_reference (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11) (i : Fin d.source.k) :
    secondBank A d capacity hK.ge (secondReferenceWire d capacity hK i) =
      firstBank A d capacity (d.reference A i) := by
  let j : Fin 11 := Fin.cast hK i
  have h := secondBank_reference A d capacity hK.ge j
  have hL : secondReferenceWire d capacity hK i =
      bodyWire secondBodyWidth (questionWires capacity) (Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth) j) :=
    Fin.ext rfl
  have hR : referenceBank A d capacity hK.ge j = firstBank A d capacity (d.reference A i) := Fin.ext rfl
  rwa [← hL, hR] at h

theorem secondBank_external (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (i : Fin (secondCoreWidth capacity)) (hi : ¬sourceReferenceSlot capacity i) :
    secondBank A d capacity hK i = Fin.natAdd (d.width A) i := dif_neg hi

theorem secondReferenceSlot_index (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (i : Fin (secondCoreWidth capacity)) (hi : sourceReferenceSlot capacity i) :
    ∃ r, secondReferenceWire d capacity hK r = i := by
  let j : Fin d.source.k := ⟨i.val - questionWires capacity, by have h := hi.2; omega⟩
  refine ⟨j, Fin.ext ?_⟩
  change questionWires capacity + (i.val - questionWires capacity) = i.val
  have h := hi.1
  omega

theorem secondBank_firstFiber (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (x : Qubits (scheduleWidth A d capacity)) (y : Qubits (secondCoreWidth capacity)) :
    Steane.replaceBits (secondBank A d capacity hK.ge) x y ∘ firstBank A d capacity =
      Steane.replaceBits (d.reference A) (x ∘ firstBank A d capacity) (y ∘ secondReferenceWire d capacity hK) := by
  let l := firstBank A d capacity
  let r := secondBank A d capacity hK.ge
  let p := secondReferenceWire d capacity hK
  funext i
  change Steane.replaceBits r x y (l i) =
    Steane.replaceBits (d.reference A) (x ∘ l) (y ∘ p) i
  by_cases hi : ∃ j, d.reference A j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [← secondBank_full_reference A d capacity hK j, Steane.replaceBits_inside, Steane.replaceBits_inside]
    rfl
  · rw [Steane.replaceBits_outside _ _ _ _ hi]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    by_cases hRef : sourceReferenceSlot capacity j
    · obtain ⟨k, rfl⟩ := secondReferenceSlot_index d capacity hK j hRef
      change secondBank A d capacity hK.ge (p k) = l i at hj
      rw [secondBank_full_reference A d capacity hK] at hj
      exact hi ⟨k, l.injective hj⟩
    · have hv := congrArg Fin.val ((secondBank_external A d capacity hK.ge j hRef).symm.trans hj)
      change d.width A + j.val = i.val at hv
      have hi := i.isLt
      omega

theorem secondBank_off_unusedSuffix (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (i : Fin (secondCoreWidth capacity)) (hi : sourceReferenceSlot capacity i) :
    ¬∃ j, secondBank A d capacity hK.ge j = Fin.natAdd (d.width A) i := by
  rintro ⟨j, hj⟩
  by_cases hRef : sourceReferenceSlot capacity j
  · obtain ⟨k, rfl⟩ := secondReferenceSlot_index d capacity hK j hRef
    rw [secondBank_full_reference A d capacity hK] at hj
    have hv := congrArg Fin.val hj
    change (d.reference A k).val = d.width A + i.val at hv
    have h := (d.reference A k).isLt
    omega
  · have hv := (Fin.natAddEmb (d.width A)).injective
      ((secondBank_external A d capacity hK.ge j hRef).symm.trans hj)
    exact hRef (hv.symm ▸ hi)

theorem secondBank_suffixFiber (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (x : Qubits (scheduleWidth A d capacity)) (y : Qubits (secondCoreWidth capacity)) :
    freshSuffix A d capacity (Steane.replaceBits (secondBank A d capacity hK.ge) x y) ↔
      secondUnusedSuffix A d capacity x ∧
        (∀ i, ¬sourceReferenceSlot capacity i → y i = false) := by
  let r := secondBank A d capacity hK.ge
  have hReserved (i : Fin (secondCoreWidth capacity)) (hi : sourceReferenceSlot capacity i) :
      Steane.replaceBits r x y (Fin.natAdd (d.width A) i) = x (Fin.natAdd (d.width A) i) :=
    Steane.replaceBits_outside _ _ _ _ (secondBank_off_unusedSuffix A d capacity hK i hi)
  have hFresh (i : Fin (secondCoreWidth capacity)) (hi : ¬sourceReferenceSlot capacity i) :
      Steane.replaceBits r x y (Fin.natAdd (d.width A) i) = y i := by
    rw [← secondBank_external A d capacity hK.ge i hi, Steane.replaceBits_inside]
  constructor
  · exact fun h => ⟨fun i hi => (hReserved i hi).symm.trans (h i),
      fun i hi => (hFresh i hi).symm.trans (h i)⟩
  · rintro ⟨h₁, h₂⟩ i
    by_cases hi : sourceReferenceSlot capacity i
    · exact (hReserved i hi).trans (h₁ i hi)
    · exact (hFresh i hi).trans (h₂ i hi)

theorem secondCore_zero_off_reference (capacity : ℕ) (y : Qubits (secondCoreWidth capacity)) :
    (∀ i, ¬sourceReferenceSlot capacity i → y i = false) ↔
      (y ∘ selectorWire secondBodyWidth (questionWires capacity) = fun _ => false) ∧
      (∀ i, y (cleanWire secondBodyWidth (questionWires capacity) i) = false) ∧
      (∀ i : Fin secondBodyWidth, 11 ≤ i.val → y (bodyWire secondBodyWidth (questionWires capacity) i) = false) := by
  have hSel (i : Fin (questionWires capacity)) :
      ¬sourceReferenceSlot capacity (selectorWire secondBodyWidth (questionWires capacity) i) := by
    intro hi
    exact (Nat.not_le_of_lt i.isLt) hi.1
  have hClean (i : Fin (questionWires capacity)) :
      ¬sourceReferenceSlot capacity (cleanWire secondBodyWidth (questionWires capacity) i) := by
    intro hi
    have hv := hi.2
    change questionWires capacity + secondBodyWidth + i.val < questionWires capacity + 11 at hv
    change questionWires capacity + 22 + i.val < questionWires capacity + 11 at hv
    omega
  have hBody (i : Fin secondBodyWidth) :
      ¬sourceReferenceSlot capacity (bodyWire secondBodyWidth (questionWires capacity) i) ↔ 11 ≤ i.val := by
    change ¬ (questionWires capacity ≤ questionWires capacity + i.val ∧
      questionWires capacity + i.val < questionWires capacity + 11) ↔ _
    omega
  constructor
  · intro h
    exact ⟨funext fun i => h _ (hSel i), fun i => h _ (hClean i), fun i hi => h _ ((hBody i).mpr hi)⟩
  · rintro ⟨hs, hc, hb⟩ i hi
    rcases selector_body_clean_cover secondBodyWidth (questionWires capacity) i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact congrFun hs j
    · exact hb j ((hBody j).mp hi)
    · exact hc j

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestConjugationReadouts


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private def cvqcPrivate6_productChoice (r : ParityLabel 9) (j : Fin 3) : Small 9 :=
  ![.parity r, .auxiliaryX, .productX r] j

private theorem cvqcPrivate6_productPair (r : ParityLabel 9) : CommutingObservablePair (.small (.parity r)) (.small .auxiliaryX) :=
  ⟨observableSmall_square _, observableSmall_square _, by
    rw [observableMatrix_parity, observableMatrix_flagX]
    exact parityWithAux_commutes_X r conditionalFlag (by decide)⟩

private theorem cvqcPrivate6_productXCharacterization_bits (r : ParityLabel 9) (j : Fin 3)
    (x y : Qubits secondBodyWidth) :
    (productXCharacterization r j).acceptsReport (bodyReport y) (bodyReport x) =
      (reportBit y 0 == if j = 0 then reportBit x 0 else if j = 1 then reportBit x 1
        else xor (reportBit x 0) (reportBit x 1)) := by
  change (productXCharacterization r j).accepts ((bodyReport y).take 1) ((bodyReport x).take 2) = _
  rw [take_single, take_pair]
  rfl

theorem idealProductXCharacterization_perfect (r : ParityLabel 9) (j : Fin 3)
    (h : (productXCharacterization r j).WithinFrame) :
    idealSourceTrialScore (productXCharacterization r j) h = 1 := by
  apply idealSinglePair_of_projection (.small (.parity r)) (.small .auxiliaryX) (.small (cvqcPrivate6_productChoice r j))
    (cvqcPrivate6_productPair r) _ h rfl rfl
  intro x y hBad
  rw [cvqcPrivate6_productXCharacterization_bits] at hBad
  fin_cases j
  · refine ⟨reportBit x 0, ?_, pairProjection_eigenP _ _ (cvqcPrivate6_productPair r) _ _⟩
    intro hn
    simp [hn] at hBad
  · refine ⟨reportBit x 1, ?_, pairProjection_eigenQ _ _ (cvqcPrivate6_productPair r) _ _⟩
    intro hn
    simp [hn] at hBad
  · refine ⟨xor (reportBit x 0) (reportBit x 1), ?_, ?_⟩
    · intro hn
      simp [hn] at hBad
    · change observableMatrix (.small (.productX r)) * _ = _
      rw [observableMatrix_productX, ← observableMatrix_parity, ← observableMatrix_flagX]
      exact pairProjection_eigenProduct _ _ (cvqcPrivate6_productPair r) _ _

theorem idealProductXCharacterization_wrapper_perfect (r : ParityLabel 9) (j : Fin 3) (consistent marginal : Bool)
    (h : (wrapConsistency (productXCharacterization r j) consistent marginal).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (productXCharacterization r j) consistent marginal) h = 1 := by
  cases consistent
  · exact idealProductXCharacterization_perfect r j h
  · cases marginal
    · exact idealSameObservable_perfect (.small (cvqcPrivate6_productChoice r j)) (observableSmall_square _) h
    · exact idealSamePairObservables_perfect _ _ (cvqcPrivate6_productPair r) h

private def cvqcPrivate6_conjugateChoice (a b : ParityLabel 9) (j : Fin 4) : Small 9 :=
  ![.parity a, .parity b, .conjugate a b, .auxiliaryZ] j

private theorem cvqcPrivate6_conjugatePair (p : ParityLabel 9) :
    CommutingObservablePair (.small (.parity p)) (.small .auxiliaryZ) :=
  ⟨observableSmall_square _, observableSmall_square _, by
    rw [observableMatrix_parity, observableMatrix_flagZ]
    exact parityWithAux_commutes_Z p conditionalFlag (by decide)⟩

private theorem cvqcPrivate6_conjugateCharacterization_bits (a b : ParityLabel 9) (j : Fin 4) (s : Bool)
    (x y : Qubits secondBodyWidth) :
    (conjugateCharacterization a b j s).acceptsReport (bodyReport y) (bodyReport x) =
      (if j = 0 then s || (reportBit y 0 == reportBit x 0)
      else if j = 1 then !s || (reportBit y 0 == reportBit x 0)
      else if j = 2 then (s != reportBit x 1) || (reportBit y 0 == reportBit x 0)
      else reportBit y 0 == reportBit x 1) := by
  change (conjugateCharacterization a b j s).accepts ((bodyReport y).take 1) ((bodyReport x).take 2) = _
  rw [take_single, take_pair]
  rfl

theorem idealConjugateCharacterization_perfect (a b : ParityLabel 9) (j : Fin 4) (s : Bool)
    (h : (conjugateCharacterization a b j s).WithinFrame) :
    idealSourceTrialScore (conjugateCharacterization a b j s) h = 1 := by
  let p := if s then b else a
  apply idealSinglePair_of_projection (.small (.parity p)) (.small .auxiliaryZ)
    (.small (cvqcPrivate6_conjugateChoice a b j)) (cvqcPrivate6_conjugatePair p) _ h rfl rfl
  intro x y hBad
  rw [cvqcPrivate6_conjugateCharacterization_bits] at hBad
  fin_cases j
  · have hs : s = false := by cases s <;> simp_all
    subst s
    refine ⟨reportBit x 0, ?_, pairProjection_eigenP _ _ (cvqcPrivate6_conjugatePair p) _ _⟩
    intro hn
    simp [hn] at hBad
  · have hs : s = true := by cases s <;> simp_all
    subst s
    refine ⟨reportBit x 0, ?_, pairProjection_eigenP _ _ (cvqcPrivate6_conjugatePair p) _ _⟩
    intro hn
    simp [hn] at hBad
  · refine ⟨reportBit x 0, ?_, ?_⟩
    · intro hn
      simp [hn] at hBad
    · have hs : reportBit x 1 = s := by
        by_contra hne
        have hne' : (s != reportBit x 1) = true := bne_iff_ne.mpr (Ne.symm hne)
        simp [hne'] at hBad
      let J := pairProjection (.small (.parity p)) (.small .auxiliaryZ) (reportBit x 0) (reportBit x 1)
      have hSelect : observableMatrix (.small (.conjugate a b)) * J = observableMatrix (.small (.parity p)) * J := by
        unfold J pairProjection
        rw [hs, observableMatrix_conditional, observableMatrix_parity, observableProjector_flagZ,
          ← Matrix.mul_assoc, conditionalParity_chooses a b s, Matrix.mul_assoc]
      change observableMatrix (.small (.conjugate a b)) * J = _
      rw [hSelect]
      exact pairProjection_eigenP _ _ (cvqcPrivate6_conjugatePair p) _ _
  · refine ⟨reportBit x 1, ?_, pairProjection_eigenQ _ _ (cvqcPrivate6_conjugatePair p) _ _⟩
    intro hn
    simp [hn] at hBad

theorem idealConjugateCharacterization_wrapper_perfect (a b : ParityLabel 9) (j : Fin 4)
    (s consistent marginal : Bool) (h : (wrapConsistency (conjugateCharacterization a b j s) consistent marginal).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (conjugateCharacterization a b j s) consistent marginal) h = 1 := by
  cases consistent
  · exact idealConjugateCharacterization_perfect a b j s h
  · cases marginal
    · exact idealSameObservable_perfect (.small (cvqcPrivate6_conjugateChoice a b j)) (observableSmall_square _) h
    · exact idealSamePairObservables_perfect _ _ (cvqcPrivate6_conjugatePair (if s then b else a)) h

end

end QSampVerif.HNTest.NativeMeasurement

end


