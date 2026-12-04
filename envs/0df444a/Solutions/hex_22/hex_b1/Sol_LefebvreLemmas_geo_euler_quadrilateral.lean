-- Prove2me | solution 1 for LefebvreLemmas.geo_euler_quadrilateral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:00:01.452513+00:00
-- url     : https://prove2.me/submissions/84477bea-374c-4cfc-9d14-b1333f1c5907

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u
theorem solution {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c d : E) :
    ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - d‖ ^ 2 + ‖d - a‖ ^ 2 =
      ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 + 4 * ‖midpoint ℝ a c - midpoint ℝ b d‖ ^ 2 := by
  simp only [midpoint_eq_smul_add, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, real_inner_comm, invOf_eq_inv]
  ring
