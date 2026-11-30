-- Prove2me | solution 1 for Auto.aux_norm_iteratedDeriv_fourier_le_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:43:47.395652+00:00
-- url     : https://prove2.me/submissions/2d94acd6-4f73-4978-a181-6e5f79fd7748

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℂ) (n : ℕ)
    (hfmeas : AEStronglyMeasurable f volume)
    (hmom : ∀ j : ℕ, j ≤ n → Integrable (fun x : ℝ => |x| ^ j * ‖f x‖)) (xi : ℝ) :
    ‖iteratedDeriv n (FourierTransform.fourier f) xi‖ ≤
      (2 * Real.pi) ^ n * ∫ x : ℝ, |x| ^ n * ‖f x‖ := by
  have hvector : ∀ j : ℕ, (j : ℕ∞) ≤ (n : ℕ∞) →
      Integrable (fun x : ℝ => x ^ j • f x) := by
    intro j hj
    have hj' : j ≤ n := by exact_mod_cast hj
    apply Integrable.mono' (hmom j hj')
    · exact ((continuous_id.pow j).aestronglyMeasurable.smul hfmeas)
    · filter_upwards [] with x
      simp only [norm_smul, Real.norm_eq_abs, abs_pow]
      exact le_rfl
  rw [Real.iteratedDeriv_fourier (N := (n : ℕ∞)) hvector (by simp)]
  have hFourier (g : ℝ → ℂ) : FourierTransform.fourier g xi =
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) g xi := by
    rw [Real.fourier_eq]
    unfold VectorFourier.fourierIntegral
    apply integral_congr_ae
    filter_upwards [] with x
    rw [innerₗ_apply_apply, Real.inner_apply]
  calc
    ‖FourierTransform.fourier
        (fun x : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ n • f x) xi‖
        = ‖VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ)
            (fun x : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ n • f x) xi‖ := by
          rw [hFourier]
    _ ≤ ∫ x : ℝ, ‖(-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ n • f x‖ := by
          exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ)
            (fun x : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ n • f x) xi
    _ = (2 * Real.pi) ^ n * ∫ x : ℝ, |x| ^ n * ‖f x‖ := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with x
      have hs : ‖(-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)‖ =
          2 * Real.pi * |x| := by
        rw [norm_mul, norm_mul, norm_mul]
        norm_num [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [norm_smul, norm_pow, hs, mul_pow]
      ring
end Auto
