-- Prove2me | solution 1 for Auto.rpow_neg_half_mul_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:58:37.113352+00:00
-- url     : https://prove2.me/submissions/fd478a3b-c66f-44ed-acfb-7bde875bf435

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (g : ℝ) (hg : 0 < g) :
    g ^ (-(1 / 2 : ℝ)) * Real.sqrt g = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg]
  norm_num
end Auto
