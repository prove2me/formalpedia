-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.integral_zero_two_pi_log_cosh_sub_cos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:09:39.612625+00:00
-- url     : https://prove2.me/submissions/b95f59f1-0a92-40ad-89c5-ac0966419c5c

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_01.hex_2e.Thm_SquareMaximality_Rectangle_SharpTrapezoid_integral_logNorm_circle_sub_exp
import Theorems.hex_45.hex_7a.Thm_SquareMaximality_Rectangle_SharpTrapezoid_log_cosh_sub_cos_eq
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
theorem _root_.solution {z : ℝ} (hz : 0 < z) :
    (∫ φ in (0 : ℝ)..2 * Real.pi,
        Real.log (Real.cosh z - Real.cos φ)) =
      2 * Real.pi * (z - Real.log 2) := by
  have hnormInt : IntervalIntegrable
      (fun φ : ℝ => Real.log ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖)
      volume 0 (2 * Real.pi) := by
    exact circleIntegrable_log_norm_sub_const
      (c := 0) (a := (Real.exp z : ℂ)) 1
  calc
    (∫ φ in (0 : ℝ)..2 * Real.pi,
        Real.log (Real.cosh z - Real.cos φ)) =
        ∫ φ in (0 : ℝ)..2 * Real.pi,
          (2 * Real.log ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖ -
            Real.log 2 - z) := by
              apply intervalIntegral.integral_congr
              intro φ _hφ
              exact log_cosh_sub_cos_eq hz φ
    _ = 2 * (∫ φ in (0 : ℝ)..2 * Real.pi,
          Real.log ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖) -
          (2 * Real.pi) * Real.log 2 - (2 * Real.pi) * z := by
            rw [intervalIntegral.integral_sub
              ((hnormInt.const_mul 2).sub intervalIntegrable_const)
                intervalIntegrable_const,
              intervalIntegral.integral_sub (hnormInt.const_mul 2)
                intervalIntegrable_const,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const,
              intervalIntegral.integral_const]
            simp only [sub_zero, smul_eq_mul]
    _ = 2 * Real.pi * (z - Real.log 2) := by
          rw [integral_logNorm_circle_sub_exp hz]
          ring
end SquareMaximality.Rectangle.SharpTrapezoid
