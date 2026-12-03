-- Prove2me | solution 1 for LL_CritZeroGrid1201.cpow_neg_critical_line
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-03T01:29:42.721445+00:00
-- url     : https://prove2.me/submissions/1c332870-3867-4772-99fa-c6ab2d89115a

import Mathlib

theorem solution (x t : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) =
      Complex.exp (((-t * Real.log x : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt x : ℂ)⁻¹) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx.le]
  have hsplit :
      (Real.log x : ℂ) * (-(1 / 2 + (t : ℂ) * Complex.I)) =
        ((-t * Real.log x : ℝ) : ℂ) * Complex.I +
          ((Real.log x * (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hx, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow,
    Complex.ofReal_inv]
