-- Prove2me | solution 1 for Auto.aux_secondGaussian_scaled_normalized_deriv_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:17.102133+00:00
-- url     : https://prove2.me/submissions/75ed1396-290a-42a7-a321-8f9f4e82e77b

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
theorem _root_.solution (n : ℕ) (lambda : ℝ) (F : ℝ → ℂ) (x : ℝ)
    (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1) (hF : ContDiff ℝ n F) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ n * ‖iteratedDeriv n (fun z : ℝ => F (lambda * z)) x‖ ≤
      ((2 * Real.pi)⁻¹ : ℝ) ^ n * ‖iteratedDeriv n F (lambda * x)‖ := by
  have hlpow0 : 0 ≤ lambda ^ n := pow_nonneg hlambda0 _
  have hlpow1 : lambda ^ n ≤ 1 := by simpa using pow_le_one₀ hlambda0 hlambda1
  have hq : 0 ≤ ((2 * Real.pi)⁻¹ : ℝ) ^ n := by positivity
  rw [show iteratedDeriv n (fun z : ℝ => F (lambda * z)) =
      fun z => lambda ^ n • iteratedDeriv n F (lambda * z) by
      exact iteratedDeriv_comp_const_smul hF lambda]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlpow0]
  have hinner : lambda ^ n * ‖iteratedDeriv n F (lambda * x)‖ ≤
      ‖iteratedDeriv n F (lambda * x)‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hlpow1
  exact mul_le_mul_of_nonneg_left hinner hq
end Auto
