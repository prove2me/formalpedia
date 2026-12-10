-- Prove2me | solution 2 for BrauerEPRMatching.case1_trace_cs_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:57:10.672915+00:00
-- url     : https://prove2.me/submissions/3b655ae3-3802-4c88-8cb5-2d81e597b51c

import Mathlib.Tactic

theorem solution (a b : Int) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  nlinarith [sq_nonneg (a-b)]
