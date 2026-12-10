-- Prove2me | solution 1 for BrauerEPRMatching.asymptotic_d_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:49:47.88398+00:00
-- url     : https://prove2.me/submissions/1bcad11f-0799-4695-8f26-83e7cec4c23c

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (d W nu : Int) (hd : 1 ≤ d) (hW : nu ≤ W) :
    d * d * nu + (W - nu) ≤ d * (d * nu + (W - nu)) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hW)]
