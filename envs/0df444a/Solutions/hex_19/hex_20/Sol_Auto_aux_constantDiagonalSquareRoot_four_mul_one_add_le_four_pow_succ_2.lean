-- Prove2me | solution 2 for Auto.aux_constantDiagonalSquareRoot_four_mul_one_add_le_four_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:02.076943+00:00
-- url     : https://prove2.me/submissions/b5147d64-53c6-426d-a21a-90515e2b6587

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_ea.hex_4a.Thm_Auto_aux_constantDiagonalSquareRoot_one_add_le_four_pow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    4 * ((N + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (N + 1) := by
  calc
    4 * ((N + 1 : ℕ) : ℝ) ≤ 4 * (4 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left
        (aux_constantDiagonalSquareRoot_one_add_le_four_pow N) (by norm_num)
    _ = (4 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
end Auto
