-- Prove2me | solution 1 for Auto.thetaTOffcenter_two_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:01:42.839705+00:00
-- url     : https://prove2.me/submissions/740b9e2c-9f70-4c5a-8432-5ceb27c1b99a

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_af.hex_dc.Thm_Auto_thetaTOffcenter_sq_eq_scaled
public import Theorems.hex_a3.hex_00.Thm_Auto_thetaTOffcenter_scaled_neg
public import Theorems.hex_61.hex_d3.Thm_Auto_aux_twoBump_pointwise_sameExponent


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (a b : ℝ) :
    bracketBump a ^ 2 * bracketBump b ^ 2 ≤
      2 * bracketBump (a - b) ^ 2 * (bracketBump a ^ 2 + bracketBump b ^ 2) := by
  rw [thetaTOffcenter_sq_eq_scaled, thetaTOffcenter_sq_eq_scaled, thetaTOffcenter_sq_eq_scaled]
  rw [← thetaTOffcenter_scaled_neg b]
  calc
    scaledBracketBumpReal 2 1 a * scaledBracketBumpReal 2 1 (-b) ≤
        Real.rpow 2 ((2 : ℝ) - 1) * scaledBracketBumpReal 2 1 (a - b) *
          (scaledBracketBumpReal 2 1 a + scaledBracketBumpReal 2 1 (-b)) :=
      aux_twoBump_pointwise_sameExponent 2 1 1 a (-b)
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 1) le_rfl
    _ = 2 * scaledBracketBumpReal 2 1 (a - b) *
          (scaledBracketBumpReal 2 1 a + scaledBracketBumpReal 2 1 (-b)) := by
      norm_num [Real.rpow_one]
end Auto
