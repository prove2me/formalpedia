-- Prove2me | solution 1 for GlobalTheory.Core.Deg.exp_pair_le_six_fifths
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:30:25.985488+00:00
-- url     : https://prove2.me/submissions/69f2d71c-c507-4931-a202-16f91f67c1a9

import Mathlib

set_option autoImplicit false
noncomputable section

theorem solution : Real.exp (3 / 256) * Real.exp (3 / 256) ≤ 6 / 5 := by
  have h := Real.add_one_le_exp (-(3 / 256 : ℝ))
  have h2 : Real.exp (3 / 256) * Real.exp (-(3 / 256)) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (3 / 256 : ℝ)
  have hle : Real.exp (3 / 256) * (253 / 256) ≤ 1 := by
    calc Real.exp (3 / 256) * (253 / 256) ≤ Real.exp (3 / 256) * Real.exp (-(3 / 256)) :=
          mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ = 1 := h2
  nlinarith
