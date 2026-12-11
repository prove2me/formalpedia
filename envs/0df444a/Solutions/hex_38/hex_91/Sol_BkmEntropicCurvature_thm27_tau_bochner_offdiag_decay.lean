-- Prove2me | solution 1 for BkmEntropicCurvature.thm27_tau_bochner_offdiag_decay
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:21:59.430185+00:00
-- url     : https://prove2.me/submissions/0beddaea-171b-40ca-9237-23a9814de311

import Mathlib

theorem solution (tau w : Int) (htau : tau > 0) (hw : w ≠ 0) :
    1 + tau * tau * w * w > tau * tau := by
  have h1 : w * w ≥ 1 := by
    rcases lt_or_gt_of_ne hw with h | h <;> nlinarith
  nlinarith [mul_pos htau htau]
