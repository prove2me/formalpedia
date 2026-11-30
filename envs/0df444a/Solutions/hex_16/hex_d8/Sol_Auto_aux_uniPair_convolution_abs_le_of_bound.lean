-- Prove2me | solution 1 for Auto.aux_uniPair_convolution_abs_le_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:28:34.969005+00:00
-- url     : https://prove2.me/submissions/351889d9-7d26-4c06-9f15-ed73ce1766a5

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (f k : ℝ → ℝ) (C x : ℝ)
    (hf : Integrable f) (hk : Integrable k)
    (hk_nonneg : ∀ t, 0 ≤ k t) (hk_mass : ∫ t : ℝ, k t = 1)
    (hbound : ∀ t, |f t| ≤ C) :
    |(f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x| ≤ C := by
  rw [MeasureTheory.convolution_mul_swap]
  have hprod : Integrable (fun t : ℝ => f (x - t) * k t) := by
    refine (hk.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (hf.comp_sub_left x).aestronglyMeasurable.mul hk.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      change |f (x - t)| * |k t| ≤ C * k t
      rw [abs_of_nonneg (hk_nonneg t)]
      exact mul_le_mul_of_nonneg_right (hbound (x - t)) (hk_nonneg t)
  calc
    |∫ t : ℝ, f (x - t) * k t| = ‖∫ t : ℝ, f (x - t) * k t‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ t : ℝ, ‖f (x - t) * k t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, C * k t := by
      apply integral_mono hprod.norm (hk.const_mul C)
      intro t
      change ‖f (x - t) * k t‖ ≤ C * k t
      rw [norm_mul, Real.norm_eq_abs]
      change |f (x - t)| * |k t| ≤ C * k t
      rw [abs_of_nonneg (hk_nonneg t)]
      exact mul_le_mul_of_nonneg_right (hbound (x - t)) (hk_nonneg t)
    _ = C := by rw [integral_const_mul, hk_mass, mul_one]
end Auto
