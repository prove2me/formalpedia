-- Prove2me | solution 1 for Auto.aux_standardBump_fourier_iteratedDeriv_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:15:50.207547+00:00
-- url     : https://prove2.me/submissions/541b25e4-2532-4d26-a3d5-fd19e563f9ea

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5f.hex_19.Thm_Auto_aux_standardBump_aestronglyMeasurable
public import Theorems.hex_20.hex_98.Thm_Auto_aux_norm_iteratedDeriv_fourier_le_moment
public import Theorems.hex_d9.hex_57.Thm_Auto_aux_standardBump_weighted_norm_integrable
public import Theorems.hex_1f.hex_7a.Thm_Auto_aux_standardBump_weighted_norm_integral_two_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ) :
    ‖iteratedDeriv 2 (FourierTransform.fourier
      (fun x : ℝ => (standardBump x : ℂ))) xi‖ ≤ (2 : ℝ) ^ 18 := by
  let f : ℝ → ℂ := fun x => (standardBump x : ℂ)
  have hfmeas : AEStronglyMeasurable f volume := by
    exact Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      aux_standardBump_aestronglyMeasurable
  have hmom : ∀ j : ℕ, j ≤ 2 → Integrable (fun x : ℝ => |x| ^ j * ‖f x‖) := by
    intro j hj
    interval_cases j
    · simpa only [f, pow_zero, one_mul] using aux_standardBump_weighted_norm_integrable 0
    · simpa only [f, pow_one] using aux_standardBump_weighted_norm_integrable 1
    · simpa only [f] using aux_standardBump_weighted_norm_integrable 2
  have hderiv := aux_norm_iteratedDeriv_fourier_le_moment f 2 hfmeas hmom xi
  have hscale0 : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_le_four]
  have hscale : (2 * Real.pi) ^ 2 ≤ 64 := by
    have hsquare := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (by norm_num : (0 : ℝ) ≤ 8)).mpr hscale0
    norm_num at hsquare ⊢
    exact hsquare
  have hmoment : ∫ x : ℝ, |x| ^ 2 * ‖f x‖ ≤ 64 := by
    simpa only [f] using aux_standardBump_weighted_norm_integral_two_le
  have hmomentNonneg : 0 ≤ ∫ x : ℝ, |x| ^ 2 * ‖f x‖ :=
    integral_nonneg fun x => mul_nonneg (pow_nonneg (abs_nonneg x) _) (norm_nonneg _)
  calc
    ‖iteratedDeriv 2 (FourierTransform.fourier
        (fun x : ℝ => (standardBump x : ℂ))) xi‖ =
        ‖iteratedDeriv 2 (FourierTransform.fourier f) xi‖ := by rfl
    _ ≤ (2 * Real.pi) ^ 2 * ∫ x : ℝ, |x| ^ 2 * ‖f x‖ := hderiv
    _ ≤ 64 * 64 := mul_le_mul hscale hmoment hmomentNonneg (by norm_num)
    _ ≤ (2 : ℝ) ^ 18 := by norm_num
end Auto
