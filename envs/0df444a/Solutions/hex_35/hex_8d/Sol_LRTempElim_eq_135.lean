-- Prove2me | solution 1 for LRTempElim.eq_135
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:19:19.728072+00:00
-- url     : https://prove2.me/submissions/c5a505d4-cabf-4577-891b-a4d5ca752db3

import Mathlib
import Definitions.hex_c2.hex_e5.Def_LRTempElim_Logistic

open MeasureTheory ProbabilityTheory

open LRTempElim

namespace LRTempElimAux

open scoped ENNReal NNReal

theorem sig_prod (u : ℝ) :
    Real.sigmoid u * (1 - Real.sigmoid u) = 1 / (4 * Real.cosh (u / 2) ^ 2) := by
  have h1 : Real.exp (-u) = Real.exp (-(u / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (u / 2) := Real.exp_pos _
  have hq : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
  rw [Real.sigmoid_def, Real.cosh_eq, h1]
  set p := Real.exp (u / 2)
  set q := Real.exp (-(u / 2))
  have hpq : p + q ≠ 0 := by positivity
  have h1q : 1 + q ^ 2 ≠ 0 := by positivity
  have e : 1 + q ^ 2 = q * (p + q) := by nlinarith
  rw [e]
  field_simp
  nlinarith

theorem pdf_sum (a x : ℝ) :
    gaussianPDFReal (a / 2) 1 x + gaussianPDFReal (-a / 2) 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp (-a ^ 2 / 8) *
        (2 * Real.cosh (a * x / 2))) := by
  have e1 : Real.exp (-(x - a / 2) ^ 2 / 2) =
      Real.exp (-x ^ 2 / 2) * Real.exp (-a ^ 2 / 8) * Real.exp (a * x / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(x - -a / 2) ^ 2 / 2) =
      Real.exp (-x ^ 2 / 2) * Real.exp (-a ^ 2 / 8) * Real.exp (-(a * x / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [e1, e2, Real.cosh_eq]
  ring

theorem nu_eq (a : ℝ) :
    nu a = (volume : Measure ℝ).withDensity
      ((2 : ℝ≥0∞)⁻¹ • (gaussianPDF (a / 2) 1 + gaussianPDF (-a / 2) 1)) := by
  unfold nu endpointP endpointQ
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_add_left (measurable_gaussianPDF _ _),
    ← withDensity_smul _ ((measurable_gaussianPDF _ _).add (measurable_gaussianPDF _ _))]

theorem Ia_formula (a : ℝ) :
    Ia a = Real.exp (-a ^ 2 / 8) / (4 * Real.sqrt (2 * Real.pi)) *
        ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2) * (Real.cosh (a * x / 2))⁻¹ := by
  have hm : Measurable ((2 : ℝ≥0∞)⁻¹ • (gaussianPDF (a / 2) 1 + gaussianPDF (-a / 2) 1)) :=
    ((measurable_gaussianPDF _ _).add (measurable_gaussianPDF _ _)).const_smul _
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ),
      ((2 : ℝ≥0∞)⁻¹ • (gaussianPDF (a / 2) 1 + gaussianPDF (-a / 2) 1)) x < ∞ := by
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, gaussianPDF]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hρ : ∀ x, (((2 : ℝ≥0∞)⁻¹ • (gaussianPDF (a / 2) 1 + gaussianPDF (-a / 2) 1)) x).toReal =
      2⁻¹ * (gaussianPDFReal (a / 2) 1 x + gaussianPDFReal (-a / 2) 1 x) := by
    intro x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, gaussianPDF]
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp
  unfold Ia
  rw [nu_eq, integral_withDensity_eq_integral_toReal_smul hm hlt, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hc : 0 < Real.cosh (a * x / 2) := Real.cosh_pos _
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  simp only [hρ, smul_eq_mul, pdf_sum, sig_prod]
  field_simp

theorem Ia_zero : Ia 0 = 1 / 4 := by
  have hnu : nu 0 = gaussianReal 0 1 := by
    unfold nu endpointP endpointQ
    simp only [zero_div, neg_zero]
    rw [← two_smul ℝ≥0∞ (gaussianReal 0 1), smul_smul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  have hvar : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h1 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x)
      measurable_id.aemeasurable (by simp)
    rw [← h1]
    simp
  unfold Ia
  rw [hnu]
  simp only [zero_mul, Real.sigmoid_zero]
  rw [integral_mul_const, hvar]
  norm_num

end LRTempElimAux

theorem solution :
    (∀ a : ℝ, Ia a = Real.exp (-a ^ 2 / 8) / (4 * Real.sqrt (2 * Real.pi)) *
        ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2) * (Real.cosh (a * x / 2))⁻¹) ∧
      Ia 0 = 1 / 4 :=
  ⟨LRTempElimAux.Ia_formula, LRTempElimAux.Ia_zero⟩
