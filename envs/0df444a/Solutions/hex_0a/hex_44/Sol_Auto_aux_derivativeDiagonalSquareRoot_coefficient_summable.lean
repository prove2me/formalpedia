-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_coefficient_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:36:51.569561+00:00
-- url     : https://prove2.me/submissions/b8a8bf59-9382-4e0f-994c-376db499489c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_74.hex_74.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_partialSum_le_one
public import Theorems.hex_4d.hex_36.Thm_Auto_aux_sqrtGaussianCoefficient_nonneg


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
    Summable aux_sqrtGaussianCoefficient := by
  exact _root_.summable_of_sum_range_le aux_sqrtGaussianCoefficient_nonneg
    aux_derivativeDiagonalSquareRoot_coefficient_partialSum_le_one
end Auto
