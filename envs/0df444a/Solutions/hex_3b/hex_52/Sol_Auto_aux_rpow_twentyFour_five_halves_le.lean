-- Prove2me | solution 1 for Auto.aux_rpow_twentyFour_five_halves_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:57.266734+00:00
-- url     : https://prove2.me/submissions/296e5660-b461-4c43-94a6-4e0e4cccb438

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_06.hex_4b.Thm_Auto_aux_sqrt_twentyFour_le_five

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Real.rpow 24 (5 / 2 : ℝ) ≤ 2880 := by
  calc
    Real.rpow 24 (5 / 2 : ℝ) = Real.rpow 24 (1 / 2 + 2 : ℝ) := by
      congr 1
      norm_num
    _ = Real.rpow 24 (1 / 2 : ℝ) * (24 : ℝ) ^ 2 := by
      exact Real.rpow_add_natCast (by norm_num) _ _
    _ = Real.sqrt 24 * 576 := by
      rw [show Real.rpow 24 (1 / 2 : ℝ) = Real.sqrt 24 by
        exact (Real.sqrt_eq_rpow 24).symm]
      norm_num
    _ ≤ 5 * 576 := by
      exact mul_le_mul_of_nonneg_right aux_sqrt_twentyFour_le_five (by norm_num)
    _ = 2880 := by norm_num
end Auto
