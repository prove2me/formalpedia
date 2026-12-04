-- Prove2me | solution 1 for LefebvreLemmas.ineq_abs_sin_nat_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:05.479483+00:00
-- url     : https://prove2.me/submissions/3e0a1464-a87f-4030-9936-46b2bf2ea403

import Mathlib

set_option autoImplicit false

theorem solution (x : ℝ) (n : ℕ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin (m * x) * Real.cos x + Real.cos (m * x) * Real.sin x|
        ≤ |Real.sin (m * x) * Real.cos x| + |Real.cos (m * x) * Real.sin x| := abs_add_le _ _
      _ = |Real.sin (m * x)| * |Real.cos x| + |Real.cos (m * x)| * |Real.sin x| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (m * x)| * 1 + 1 * |Real.sin x| := by
          gcongr
          · exact Real.abs_cos_le_one x
          · exact Real.abs_cos_le_one _
      _ ≤ ((m : ℝ) + 1) * |Real.sin x| := by linarith
