-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.hasDerivAt_arcsin_cos_antiderivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:53.242069+00:00
-- url     : https://prove2.me/submissions/a9072c5f-1c1a-4223-a9ff-58fb29b8a126

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_30.hex_e0.Thm_SquareMaximality_Rectangle_Entropy_sqrt_arcsin_factor
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution {u : ℝ} (hu : u ≠ 0) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        -Real.arcsin (u * Real.cos t / Real.sqrt (1 + u ^ 2)) / u)
      (parameterKernel u θ) θ := by
  let A : ℝ := Real.sqrt (1 + u ^ 2)
  let z : ℝ := u * Real.cos θ / A
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hAsq : A ^ 2 = 1 + u ^ 2 := by
    dsimp only [A]
    exact Real.sq_sqrt (by positivity)
  have hcos : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hnum : (u * Real.cos θ) ^ 2 ≤ u ^ 2 := by
    have hprod := mul_le_mul_of_nonneg_left hcos (sq_nonneg u)
    nlinarith [hprod]
  have hnumLt : (u * Real.cos θ) ^ 2 < A ^ 2 := by
    rw [hAsq]
    linarith
  have hzsq : z ^ 2 < 1 := by
    dsimp only [z]
    rw [div_pow]
    exact (div_lt_one (sq_pos_of_pos hApos)).2 hnumLt
  have hzne : z ≠ -1 := by
    intro hz
    rw [hz] at hzsq
    norm_num at hzsq
  have hzone : z ≠ 1 := by
    intro hz
    rw [hz] at hzsq
    norm_num at hzsq
  have hzderiv : HasDerivAt (fun t : ℝ => u * Real.cos t / A)
      (u * (-Real.sin θ) / A) θ :=
    (Real.hasDerivAt_cos θ).const_mul u |>.div_const A
  have harcsinComp := (Real.hasDerivAt_arcsin hzne hzone).comp θ hzderiv
  have harcsin : HasDerivAt (fun t : ℝ => Real.arcsin (u * Real.cos t / A))
      ((1 / Real.sqrt (1 - z ^ 2)) * (u * (-Real.sin θ) / A)) θ :=
    harcsinComp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _t => rfl)
  have hBpos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.2 (sub_pos.mpr hzsq)
  have hfactor :
      A * Real.sqrt (1 - z ^ 2) = Real.sqrt (1 + (u * Real.sin θ) ^ 2) := by
    simpa only [A, z] using sqrt_arcsin_factor u θ
  have hDpos : 0 < Real.sqrt (1 + (u * Real.sin θ) ^ 2) := by positivity
  have hfactor' :
      A * Real.sqrt (1 - z ^ 2) =
        Real.sqrt (1 + u ^ 2 * Real.sin θ ^ 2) := by
    convert hfactor using 1
    ring_nf
  change HasDerivAt
    (fun t : ℝ => -Real.arcsin (u * Real.cos t / A) / u)
    (Real.sin θ / Real.sqrt (1 + (u * Real.sin θ) ^ 2)) θ
  apply (harcsin.neg.div_const u).congr_deriv
  field_simp [hu, ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hDpos]
  rw [← hfactor']
  ring
end SquareMaximality.Rectangle.Entropy
