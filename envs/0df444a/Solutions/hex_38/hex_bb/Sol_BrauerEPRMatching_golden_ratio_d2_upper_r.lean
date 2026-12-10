-- Prove2me | solution 1 for BrauerEPRMatching.golden_ratio_d2_upper_r
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:59:44.335532+00:00
-- url     : https://prove2.me/submissions/2cc5cc2a-66d7-48f5-b164-a8b18135d602

import Mathlib.Tactic

theorem solution (r_num r_den : Int) (hr : r_den ≤ 2 * r_num) :
    5 * (2 * (r_den + r_num)) ≤ 6 * (r_den + 3 * r_num) := by
  omega
