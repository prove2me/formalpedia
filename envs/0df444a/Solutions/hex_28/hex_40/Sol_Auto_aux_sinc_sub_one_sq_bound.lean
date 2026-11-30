-- Prove2me | solution 1 for Auto.aux_sinc_sub_one_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:14:09.543364+00:00
-- url     : https://prove2.me/submissions/6f988e81-f899-44c1-9adf-72c2a46848ab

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
theorem _root_.solution (t : ℝ) :
    |Real.sinc t - 1| ≤ t ^ 2 := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Real.sinc_of_ne_zero ht]
  have hsin : |t - Real.sin t| ≤ |t| ^ 3 := by
    refine (Real.abs_sub_sin_le t).trans ?_
    exact div_le_self (pow_nonneg (abs_nonneg t) _) (by norm_num)
  have habspos : 0 < |t| := abs_pos.mpr ht
  have hrewrite : Real.sin t / t - 1 = (Real.sin t - t) / t := by
    field_simp
  rw [hrewrite, abs_div]
  calc
    |Real.sin t - t| / |t| = |t - Real.sin t| / |t| := by
      rw [abs_sub_comm]
    _ ≤ |t| ^ 3 / |t| :=
      div_le_div_of_nonneg_right hsin habspos.le
    _ = t ^ 2 := by
      rw [show |t| ^ 3 / |t| = |t| ^ 2 by field_simp [ne_of_gt habspos], sq_abs]
end Auto
