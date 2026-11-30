-- Prove2me | solution 1 for Auto.quarterHeightTsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:01:13.19292+00:00
-- url     : https://prove2.me/submissions/8535bdb7-63b4-46b7-ba97-158368480628

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_d0.hex_af.Thm_Auto_quarter_height_tsum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) :
    (∑' h : ℕ, ENNReal.ofReal (C * Real.rpow 2 (-((h : ℝ) / 4)))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 3 * C) :=
  quarter_height_tsum C hC
end Auto
