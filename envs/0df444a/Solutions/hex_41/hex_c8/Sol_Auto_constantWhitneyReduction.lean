-- Prove2me | solution 1 for Auto.constantWhitneyReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:34.794142+00:00
-- url     : https://prove2.me/submissions/5c5c72d1-f9e3-42a4-95ae-440ae73ac002

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_37.hex_c1.Thm_Auto_constantWhitneyGapReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
set_option exponentiation.threshold 600
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitney n < (2 : ℝ) ^ 557 := by
  unfold C_inductPositiveTermsReductionWhitney
  calc
    11 * C_inductPositiveTermsReductionWhitneyGap n <
        11 * ((127 / 128 : ℝ) * (2 : ℝ) ^ 553) :=
      mul_lt_mul_of_pos_left (constantWhitneyGapReduction hn) (by norm_num)
    _ = (1397 / 128 : ℝ) * (2 : ℝ) ^ 553 := by ring
    _ < 16 * (2 : ℝ) ^ 553 :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = (2 : ℝ) ^ 557 := by
      calc
        16 * (2 : ℝ) ^ 553 = (2 : ℝ) ^ 4 * (2 : ℝ) ^ 553 := by norm_num
        _ = (2 : ℝ) ^ (4 + 553) := by rw [← pow_add]
        _ = (2 : ℝ) ^ 557 := by norm_num
end Auto
