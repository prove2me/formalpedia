-- Prove2me | solution 1 for Auto.aux_reduction_three_rpow_seven_six_le_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:45:48.920386+00:00
-- url     : https://prove2.me/submissions/975c2620-ca9d-42b5-8656-50d1136fc03a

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
theorem _root_.solution :
    Real.rpow 3 (7 / 6 : ℝ) ≤ 4 := by
  apply (Real.rpow_le_rpow_iff
    (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (0 : ℝ) < 6)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num [Real.rpow_natCast]
end Auto
