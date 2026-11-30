-- Prove2me | solution 1 for Auto.aux_scaledBracketBumpReal_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:50:29.562211+00:00
-- url     : https://prove2.me/submissions/8f83a290-ab97-4c40-be51-8a56731f6f25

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
theorem _root_.solution (n s x : ℝ) :
    scaledBracketBumpReal n s (-x) = scaledBracketBumpReal n s x := by
  unfold scaledBracketBumpReal
  rw [mul_neg, abs_neg]
end Auto
