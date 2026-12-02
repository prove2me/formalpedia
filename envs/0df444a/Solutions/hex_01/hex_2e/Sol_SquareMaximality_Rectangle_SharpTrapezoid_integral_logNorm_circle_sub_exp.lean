-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.integral_logNorm_circle_sub_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:05.257221+00:00
-- url     : https://prove2.me/submissions/197a64cb-c885-4863-854f-a821842530a5

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution {z : ℝ} (hz : 0 < z) :
    (∫ φ in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖) =
      2 * Real.pi * z := by
  have hcircle :=
    circleAverage_log_norm_sub_const_eq_posLog
      (a := (Real.exp z : ℂ))
  have hnorm : ‖(Real.exp z : ℂ)‖ = Real.exp z := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos z)]
  have hone : 1 ≤ Real.exp z := Real.one_le_exp hz.le
  have habs : 1 ≤ |Real.exp z| := by
    rwa [abs_of_pos (Real.exp_pos z)]
  rw [Real.circleAverage_def, hnorm, Real.posLog_eq_log habs,
    Real.log_exp] at hcircle
  change (2 * Real.pi)⁻¹ *
    (∫ φ in (0 : ℝ)..2 * Real.pi,
      Real.log ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖) = z at hcircle
  have htwoPi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  field_simp [htwoPi] at hcircle
  nlinarith
end SquareMaximality.Rectangle.SharpTrapezoid
