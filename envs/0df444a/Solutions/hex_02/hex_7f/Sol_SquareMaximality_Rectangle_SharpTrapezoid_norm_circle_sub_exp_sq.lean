-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.norm_circle_sub_exp_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:05.985895+00:00
-- url     : https://prove2.me/submissions/ab2f12ca-0de6-489d-8e71-42409ca283d0

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution (z φ : ℝ) :
    ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖ ^ 2 =
      2 * Real.exp z * (Real.cosh z - Real.cos φ) := by
  calc
    ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖ ^ 2 =
        Complex.normSq (circleMap 0 1 φ - (Real.exp z : ℂ)) :=
      Complex.sq_norm _
    _ = (Real.cos φ - Real.exp z) ^ 2 + Real.sin φ ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        circleMap_zero_re, circleMap_zero_im, Complex.ofReal_re,
        Complex.ofReal_im, one_mul, sub_zero, pow_two]
    _ = 1 + Real.exp (2 * z) - 2 * Real.exp z * Real.cos φ := by
      have hexpSq : Real.exp z ^ 2 = Real.exp (2 * z) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      nlinarith [Real.sin_sq φ, hexpSq]
    _ = 2 * Real.exp z * (Real.cosh z - Real.cos φ) := by
      rw [Real.cosh_eq]
      have hcancel : Real.exp z * Real.exp (-z) = 1 := by
        rw [← Real.exp_add]
        simp
      have hsquare : Real.exp z * Real.exp z = Real.exp (2 * z) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_sub]
      field_simp
      nlinarith
end SquareMaximality.Rectangle.SharpTrapezoid
