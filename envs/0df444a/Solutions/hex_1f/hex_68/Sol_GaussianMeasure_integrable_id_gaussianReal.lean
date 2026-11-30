-- Prove2me | solution 1 for GaussianMeasure.integrable_id_gaussianReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:28.673951+00:00
-- url     : https://prove2.me/submissions/82116170-2beb-4d32-b5ff-be7b1ed72724

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution {v : NNReal} (hv : v ≠ 0) :
    Integrable id (gaussianReal 0 v) := by
  rw [gaussianReal_of_var_ne_zero 0 hv]
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 v)]
  · -- Need to show: Integrable (fun x => x * (gaussianPDF 0 v x).toReal) volume
    have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have h1 : (0 : ℝ) < (2 * (v : ℝ))⁻¹ := by
      simp only [inv_pos]
      exact mul_pos two_pos hv_pos
    have hint : Integrable (fun x : ℝ => x * exp (-(2 * (v : ℝ))⁻¹ * x ^ 2)) volume := by
      have := integrable_mul_exp_neg_mul_sq h1
      convert this using 2
    -- gaussianPDF 0 v x = ENNReal.ofReal ((√(2 * π * v))⁻¹ * exp (-(2 * v)⁻¹ * x ^ 2))
    -- So we need to show integrability of x * (√(2 * π * v))⁻¹ * exp(...)
    have hconst : (0 : ℝ) < (Real.sqrt (2 * π * v))⁻¹ := by
      simp only [inv_pos, Real.sqrt_pos]
      exact mul_pos (mul_pos two_pos Real.pi_pos) hv_pos
    have hpdf_eq : ∀ x, (gaussianPDF 0 v x).toReal = (Real.sqrt (2 * π * v))⁻¹ * exp (-(2 * (v : ℝ))⁻¹ * x ^ 2) := by
      intro x
      simp only [gaussianPDF, gaussianPDFReal, sub_zero]
      rw [ENNReal.toReal_ofReal]
      · ring_nf
      · apply mul_nonneg (le_of_lt hconst) (Real.exp_nonneg _)
    simp only [id]
    simp_rw [hpdf_eq]
    have h2 : (fun x : ℝ => x * ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * exp (-(2 * (v : ℝ))⁻¹ * x ^ 2)))
        = (fun x => (Real.sqrt (2 * π * v))⁻¹ * (x * exp (-(2 * (v : ℝ))⁻¹ * x ^ 2))) := by
      ext x; ring
    rw [h2]
    exact Integrable.const_mul hint _
  · -- PDF is a.e. less than ⊤
    exact ae_of_all _ (fun x => ENNReal.ofReal_lt_top)
end GaussianMeasure
