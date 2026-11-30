-- Prove2me | solution 1 for Auto.aux_standardBumpRadius_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:32.068821+00:00
-- url     : https://prove2.me/submissions/99cbcf49-0ce5-4605-97da-2ccd0821a4fe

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
theorem _root_.solution (i : ℕ) :
    aux_standardBumpRadius i = (2 : ℝ) ^ (-(i : ℤ) - 3) := by
  unfold aux_standardBumpRadius
  rw [show (-(i : ℤ) - 3) = -((i : ℤ) + 3) by omega, zpow_neg]
  rw [zpow_add₀ (by norm_num)]
  norm_num
  rw [← inv_pow]
  norm_num
end Auto
