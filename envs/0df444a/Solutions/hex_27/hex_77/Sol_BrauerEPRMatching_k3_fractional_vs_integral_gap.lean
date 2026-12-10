-- Prove2me | solution 1 for BrauerEPRMatching.k3_fractional_vs_integral_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:59:43.637818+00:00
-- url     : https://prove2.me/submissions/aad1f423-9bc4-4f82-9248-0c304dfc8b2b

import Mathlib.Tactic

theorem solution (d : Int) (hd : 2 ≤ d) :
    2 * d + 4 < 3 * d + 3 := by
  omega
