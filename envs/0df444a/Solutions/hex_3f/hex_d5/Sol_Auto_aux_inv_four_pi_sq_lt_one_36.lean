-- Prove2me | solution 1 for Auto.aux_inv_four_pi_sq_lt_one_36
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:29:18.560127+00:00
-- url     : https://prove2.me/submissions/7a5b8fad-d06f-47f6-969d-df2b47c627ea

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
theorem _root_.solution :
    (4 * Real.pi ^ 2)⁻¹ < (1 / 36 : ℝ) := by
  have hpiSq : 9 < Real.pi ^ 2 := by
    have h : (3 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by norm_num)
    norm_num at h
    exact h
  calc
    (4 * Real.pi ^ 2)⁻¹ < (36 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (by nlinarith)
    _ = 1 / 36 := by norm_num
end Auto
