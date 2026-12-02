-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.integral_parameterKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:01.118969+00:00
-- url     : https://prove2.me/submissions/5bce31f6-eb8c-4104-beb4-17e44cbdb3d1

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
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
theorem _root_.solution (s : ℝ) :
    (∫ u in (0 : ℝ)..1, s / Real.sqrt (1 + (u * s) ^ 2)) = Real.arsinh s := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.arsinh (t * s))
        (s / Real.sqrt (1 + (u * s) ^ 2)) u := by
    intro u _hu
    simpa only [id_eq, one_mul, mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      ((hasDerivAt_id u).mul_const s).arsinh
  have hint : IntervalIntegrable
      (fun u : ℝ => s / Real.sqrt (1 + (u * s) ^ 2)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have harg : Continuous (fun u : ℝ => 1 + (u * s) ^ 2) := by fun_prop
    exact continuous_const.div (Real.continuous_sqrt.comp harg) fun u => by positivity
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
end SquareMaximality.Rectangle.Entropy
