-- Prove2me | solution 1 for Auto.aux_scaledBracketBump_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:29:13.81506+00:00
-- url     : https://prove2.me/submissions/5a9ad71e-59ed-4da5-93bb-deab25a196f0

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
theorem _root_.solution (N : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 ≤ scaledBracketBump N s x := by
  unfold scaledBracketBump
  positivity
end Auto
