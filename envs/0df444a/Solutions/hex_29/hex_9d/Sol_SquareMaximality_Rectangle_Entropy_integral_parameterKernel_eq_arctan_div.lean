-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.integral_parameterKernel_eq_arctan_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:05:55.246731+00:00
-- url     : https://prove2.me/submissions/d03e939c-22dc-4d64-8426-8388714748ac

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_07.hex_3f.Thm_SquareMaximality_Rectangle_Entropy_hasDerivAt_arcsin_cos_antiderivative
import Theorems.hex_f4.hex_42.Thm_SquareMaximality_Rectangle_Entropy_parameterKernel_continuous_right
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
theorem _root_.solution {u : ℝ} (hu : u ≠ 0) :
    (∫ θ in (0 : ℝ)..Real.pi / 2, parameterKernel u θ) =
      Real.arctan u / u := by
  let antiderivative : ℝ → ℝ := fun θ =>
    -Real.arcsin (u * Real.cos θ / Real.sqrt (1 + u ^ 2)) / u
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt antiderivative (parameterKernel u θ) θ := by
    intro θ _hθ
    exact hasDerivAt_arcsin_cos_antiderivative hu θ
  have hint : IntervalIntegrable (parameterKernel u) volume 0 (Real.pi / 2) :=
    (parameterKernel_continuous_right u).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [antiderivative]
  rw [Real.cos_pi_div_two, Real.cos_zero, mul_zero, zero_div, Real.arcsin_zero,
    neg_zero, zero_div, mul_one, Real.arctan_eq_arcsin]
  ring
end SquareMaximality.Rectangle.Entropy
