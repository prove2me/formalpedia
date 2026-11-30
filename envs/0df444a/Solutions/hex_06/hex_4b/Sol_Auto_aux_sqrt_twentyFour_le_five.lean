-- Prove2me | solution 1 for Auto.aux_sqrt_twentyFour_le_five
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:49:52.225248+00:00
-- url     : https://prove2.me/submissions/ef41ac2b-0d08-4d88-ab2d-0c8bdf17a518

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : Real.sqrt 24 ≤ 5 := by
  have hsquare : (Real.sqrt 24) ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg (24 : ℝ)]
end Auto
