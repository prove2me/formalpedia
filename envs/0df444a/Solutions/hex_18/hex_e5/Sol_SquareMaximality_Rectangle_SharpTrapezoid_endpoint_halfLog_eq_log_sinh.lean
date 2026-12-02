-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.endpoint_halfLog_eq_log_sinh
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:04.50332+00:00
-- url     : https://prove2.me/submissions/6279bdb3-58e3-4b05-8dfd-9157e4c18e44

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
    (Real.log (Real.cosh z - 1) + Real.log (Real.cosh z + 1)) / 2 =
      Real.log (Real.sinh z) := by
  have hc : 1 < Real.cosh z := Real.one_lt_cosh.mpr (ne_of_gt hz)
  have hm : Real.cosh z - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hc)
  have hp : Real.cosh z + 1 ≠ 0 := ne_of_gt (by linarith)
  have hs : Real.sinh z ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hz)
  calc
    (Real.log (Real.cosh z - 1) + Real.log (Real.cosh z + 1)) / 2 =
        Real.log ((Real.cosh z - 1) * (Real.cosh z + 1)) / 2 := by
          rw [Real.log_mul hm hp]
    _ = Real.log (Real.sinh z ^ 2) / 2 := by
          congr 2
          nlinarith [Real.cosh_sq_sub_sinh_sq z]
    _ = Real.log (Real.sinh z) := by
          rw [pow_two, Real.log_mul hs hs]
          ring
end SquareMaximality.Rectangle.SharpTrapezoid
