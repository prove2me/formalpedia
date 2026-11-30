-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpDecay_two_five_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:30:48.964965+00:00
-- url     : https://prove2.me/submissions/10002385-c558-4178-b36c-0d4344016625

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3b.hex_52.Thm_Auto_aux_rpow_twentyFour_five_halves_le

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
    C_gaussianBumpDecay 2 5 ≤ 328320 := by
  unfold C_gaussianBumpDecay
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
  change Real.rpow 114 1 * Real.rpow 24 (5 / 2 : ℝ) ≤ 328320
  rw [show Real.rpow 114 1 = 114 by norm_num [Real.rpow_one]]
  calc
    114 * Real.rpow 24 (5 / 2 : ℝ) ≤ 114 * 2880 := by
      exact mul_le_mul_of_nonneg_left aux_rpow_twentyFour_five_halves_le (by norm_num)
    _ = 328320 := by norm_num
end Auto
