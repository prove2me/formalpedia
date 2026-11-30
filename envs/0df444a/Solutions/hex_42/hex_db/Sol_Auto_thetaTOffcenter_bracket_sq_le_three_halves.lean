-- Prove2me | solution 1 for Auto.thetaTOffcenter_bracket_sq_le_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:20.491232+00:00
-- url     : https://prove2.me/submissions/d71204a2-d954-4fe5-8c56-7d314418ed61

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_34.hex_be.Thm_Auto_thetaTOffcenter_bracket_pos
public import Theorems.hex_d9.hex_a4.Thm_Auto_thetaTOffcenter_bracket_le_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    bracketBump x ^ 2 ≤ Real.rpow (bracketBump x) (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge
    (thetaTOffcenter_bracket_pos x) (thetaTOffcenter_bracket_le_one x) (by norm_num)
end Auto
