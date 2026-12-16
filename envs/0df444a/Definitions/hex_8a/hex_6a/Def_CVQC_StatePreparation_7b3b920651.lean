-- Prove2me | Definitions.hex_8a.hex_6a.Def_CVQC_StatePreparation_7b3b920651
-- name    : CVQC_StatePreparation_7b3b920651
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T22:42:09.287775+00:00
-- url     : https://prove2.me/theorems/8a6a11fd-2895-5348-b04c-e8278d8e6b7c
-- title:
--   Source dilation for the native Hadamard–nonlocality test
-- statement:
--   - **HN Source Dilation.** Fill the left matrix index with the exact dilation output coordinates, retaining the original encrypted first report family and its weights.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNSourceDilation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceDilation.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceDilation.lean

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

import Definitions.hex_39.hex_0b.Def_CVQC_Authentication_6717cdb56e
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_12.hex_65.Def_CVQC_StatePreparation_47516077c8



set_option autoImplicit false
set_option maxRecDepth 1800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev sourceDilationProduct {R I C : Type*} [Fintype I] (A : Matrix R I ℂ) (B : Matrix I C ℂ) : Matrix R C ℂ :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

scoped infixl:70 " *ₘ " => sourceDilationProduct

noncomputable def sourceQuestionDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) : Matrix (Qubits n) (Qubits n) ℂ :=
  let ℓ := Question.frameWidth 9
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length, Matrix.vecMulVec (φ r) (star (φ r))

/-- Fill the left matrix index with the exact dilation output coordinates,
retaining the original encrypted first report family and its weights. -/
theorem sourceQuestionDensity_mass {n : ℕ} {I : Type*} [Fintype I] (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (q : Question 9) (D : Matrix I (Qubits n) ℂ) :
    let ℓ := Question.frameWidth 9
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
    refMass (sourceQuestionDensity S κ L first prep q) D =
      ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length, bornWeight (D *ᵥ φ r) := by
  dsimp only [sourceQuestionDensity]
  rw [refMass_sum]
  exact Finset.sum_congr rfl fun r _ => refMass_ket _ D

theorem sourceQuestionDensity_error {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (D : Matrix (Qubits n) (Qubits n) ℂ) :
    refMass (sourceQuestionDensity S κ L first prep q) D = sourceQuestionError S κ L first prep q D :=
  sourceQuestionDensity_mass S κ L first prep q D

noncomputable def sourceSignedDilation {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    Matrix (MinusBasis 9 (Qubits n)) (Qubits n) ℂ :=
  minusSectorDilation (compiledPauliMatrix B j)

theorem sourceSignedDilation_isometry {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    (sourceSignedDilation B j)ᴴ *ₘ sourceSignedDilation B j = 1 :=
  minusSectorDilation_isometry _ (compiledPauliMatrix_sign B j) (compiledPauliMatrix_isometry B j)

/-- Gowers–Hatami stability in the signed regular sector on the native
source ensemble, with no loss when restricting to that sector. -/
theorem sourceSignedDilation_intertwining {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (q : Question 9) (j : Fin 9) (g : ExtendedPauli 9) :
    let V := sourceSignedDilation B j
    let f := compiledPauliMatrix B j
    refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ f g - minusSectorAction g *ₘ V) =
      (Fintype.card (ExtendedPauli 9) : ℝ)⁻¹ *
        ∑ h, sourceQuestionError S κ L first prep q (f h * f g - f (h * g)) := by
  calc
    _ = (Fintype.card (ExtendedPauli 9) : ℝ)⁻¹ * ∑ h,
        refMass (sourceQuestionDensity S κ L first prep q)
          (compiledPauliMatrix B j h *ₘ compiledPauliMatrix B j g - compiledPauliMatrix B j (h * g)) :=
      minusSectorDilation_intertwining_mass _ (compiledPauliMatrix_sign B j) g _
    _ = _ := by simp only [sourceQuestionDensity_error]

theorem sourceSignedDilation_intertwining_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (q : Question 9) (j : Fin 9) (g : ExtendedPauli 9) (loss : ℝ)
    (h : ∀ t, let f := compiledPauliMatrix B j
      sourceQuestionError S κ L first prep q (f t * f g - f (t * g)) ≤ loss) :
    let V := sourceSignedDilation B j
    let f := compiledPauliMatrix B j
    refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ f g - minusSectorAction g *ₘ V) ≤ loss := by
  dsimp only
  rw [sourceSignedDilation_intertwining]
  have hCard : 0 < (Fintype.card (ExtendedPauli 9) : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (Fintype.card (ExtendedPauli 9) : ℝ)⁻¹ * ∑ _ : ExtendedPauli 9, loss :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (inv_nonneg.mpr hCard.le)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hCard.ne', one_mul]

theorem sourceSignedDilation_measured_intertwining_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (q : Question 9) (j : Fin 9) (g : ExtendedPauli 9) (W : Matrix (Qubits n) (Qubits n) ℂ)
    (multiplicationLoss approximationLoss : ℝ)
    (hMul : ∀ t, let f := compiledPauliMatrix B j
      sourceQuestionError S κ L first prep q (f t * f g - f (t * g)) ≤ multiplicationLoss)
    (hApprox : sourceQuestionError S κ L first prep q (compiledPauliMatrix B j g - W) ≤ approximationLoss) :
    let V := sourceSignedDilation B j
    refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ W - minusSectorAction g *ₘ V) ≤
      2 * (multiplicationLoss + approximationLoss) := by
  let V := sourceSignedDilation B j
  let f := compiledPauliMatrix B j
  let T := minusSectorAction (A := Qubits n) g
  let D := V *ₘ f g - T *ₘ V
  let E := f g - W
  let ℓ := Question.frameWidth 9
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  let ρ := sourceQuestionDensity S κ L first prep q
  have hIso : Vᴴ *ₘ V = 1 := sourceSignedDilation_isometry B j
  have hFirst : refMass ρ D ≤ multiplicationLoss :=
    sourceSignedDilation_intertwining_le S κ L first B prep q j g multiplicationLoss hMul
  have hSecond : refMass ρ (V *ₘ E) ≤ approximationLoss := by
    change refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ E) ≤ _
    rw [sourceQuestionDensity_mass]
    simp only [← Matrix.mulVec_mulVec, bornWeight_isometry V hIso]
    exact hApprox
  have hEq : V *ₘ W - T *ₘ V = D - V *ₘ E := by
    unfold D E
    rw [show V *ₘ (f g - W) = V *ₘ f g - V *ₘ W from Matrix.mul_sub _ _ _]
    abel
  change refMass ρ (V *ₘ W - T *ₘ V) ≤ _
  rw [hEq]
  have hTri (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := bornWeight_sub_le (D *ᵥ φ r) ((V *ₘ E) *ᵥ φ r)
  have h := Finset.sum_le_sum (s := Finset.univ (α := CompiledCHSHRecord S κ L ℓ first.outW.length)) fun r _ => hTri r
  simp only [← Matrix.sub_mulVec, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hFinal : refMass ρ (D - V *ₘ E) ≤ 2 * refMass ρ D + 2 * refMass ρ (V *ₘ E) := by
    unfold ρ
    rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass, sourceQuestionDensity_mass]
    exact h
  linarith only [hFinal, hFirst, hSecond]

end QSampVerif.HNTest


