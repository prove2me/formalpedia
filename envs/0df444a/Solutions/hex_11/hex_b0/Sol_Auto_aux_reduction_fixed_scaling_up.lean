-- Prove2me | solution 1 for Auto.aux_reduction_fixed_scaling_up
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:12.30226+00:00
-- url     : https://prove2.me/submissions/98f838b3-ece7-46e1-b36a-17bcb4fe82e1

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
theorem _root_.solution (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * x) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) s x := by
  have hsqrt0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsqrt1 : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hbase : 1 + |s⁻¹ * x| ≤ 1 + |s⁻¹ * (Real.sqrt 2 * x)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hs,
      abs_of_nonneg hsqrt0]
    gcongr
    simpa using mul_le_mul_of_nonneg_right hsqrt1 (abs_nonneg x)
  unfold scaledBracketBumpReal
  apply mul_le_mul_of_nonneg_left
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
  · exact inv_nonneg.mpr hs.le
end Auto
