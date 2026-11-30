-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_coefficient_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:22:25.522409+00:00
-- url     : https://prove2.me/submissions/44cfa4ac-5231-42ef-ac07-7bb7898667ae

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9e.hex_06.Thm_Auto_aux_sqrtGaussianCoefficient_succ


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    (2 * (n : ℝ) + 2) * aux_sqrtGaussianCoefficient n -
      (2 * ((n + 1 : ℕ) : ℝ) + 2) * aux_sqrtGaussianCoefficient (n + 1) =
        aux_sqrtGaussianCoefficient n := by
  rw [aux_sqrtGaussianCoefficient_succ]
  push_cast
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  field_simp [ne_of_gt hpos]
  ring
end Auto
