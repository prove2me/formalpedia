-- Prove2me | solution 1 for TaylorBound.sq_deviation_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:23.773824+00:00
-- url     : https://prove2.me/submissions/76266faf-cb53-4d00-b71d-11344b4c5196

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution (x : RademacherSpace n) (hx : x 0 = 1 ∨ x 0 = -1) :
    (aPlusProd n 0 x - rademacherSumProd n x)^2 +
    (aMinusProd n 0 x - rademacherSumProd n x)^2 = 4 / n := by
  unfold aPlusProd aMinusProd
  simp only [add_sub_cancel_left, sub_sub_cancel_left]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  rcases hx with h | h
  · -- x 0 = 1
    simp only [h, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
    rw [hsqrt_sq]
    ring
  · -- x 0 = -1
    simp only [h, sub_neg_eq_add, one_add_one_eq_two, add_neg_cancel, zero_div]
    field_simp
    rw [hsqrt_sq]
    ring
end TaylorBound
