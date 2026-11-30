-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_two_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:35:09.832955+00:00
-- url     : https://prove2.me/submissions/7edcc212-1520-4390-84e6-960ad249f073

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b2.hex_cd.Thm_Auto_aux_C_secondGaussianEstimate_two_lt_value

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
    C_secondGaussianEstimate 2 < (2 : ℝ) ^ 38 := by
  calc
    C_secondGaussianEstimate 2 < 159359088384 := aux_C_secondGaussianEstimate_two_lt_value
    _ < (2 : ℝ) ^ 38 := by norm_num
end Auto
