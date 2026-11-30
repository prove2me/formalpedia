-- Prove2me | solution 1 for Auto.aux_reduction_mixed_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:45:35.147416+00:00
-- url     : https://prove2.me/submissions/4b9db59e-25b0-40e5-ab63-d2899ef38056

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w0 w1 : ℝ) :
    |w0 + w1| ≤ 3 * |w1| ∨
      |Real.sqrt 2 * w0| ≤ 3 * |w0 - w1| := by
  by_cases h : |w0 + w1| ≤ 3 * |w1|
  · exact Or.inl h
  · right
    have hstrict : 3 * |w1| < |w0 + w1| := lt_of_not_ge h
    have hadd : |w0 + w1| ≤ |w0| + |w1| := abs_add_le _ _
    have hw1 : 2 * |w1| < |w0| := by linarith
    have hsub : |w0| ≤ |w0 - w1| + |w1| := by
      simpa using (abs_sub_le w0 w1 0)
    have hsqrt : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [abs_nonneg w0, abs_nonneg w1, abs_nonneg (w0 - w1),
      Real.sqrt_nonneg (2 : ℝ)]
end Auto
