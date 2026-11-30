-- Prove2me | solution 1 for Auto.constantIncreaseDataBracketDomination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:26:57.297136+00:00
-- url     : https://prove2.me/submissions/2c4d87a1-34c6-495f-9e0b-3598bb39a190

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_8b.hex_80.Thm_Auto_aux_rhoKernelsReduction_lt_three_fifths_two_pow_66

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    C_increaseDataBracketDomination < (3 / 5 : ℝ) * (2 : ℝ) ^ (76 : ℕ) := by
  unfold C_increaseDataBracketDomination
  calc
    (2 : ℝ) ^ 10 * C_rhoKernelsReduction <
        (2 : ℝ) ^ 10 * ((3 / 5 : ℝ) * (2 : ℝ) ^ (66 : ℕ)) :=
      mul_lt_mul_of_pos_left aux_rhoKernelsReduction_lt_three_fifths_two_pow_66
        (by positivity)
    _ = (3 / 5 : ℝ) * (2 : ℝ) ^ (76 : ℕ) := by norm_num
end Auto
