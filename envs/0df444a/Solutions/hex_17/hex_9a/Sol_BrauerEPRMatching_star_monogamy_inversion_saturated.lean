-- Prove2me | solution 1 for BrauerEPRMatching.star_monogamy_inversion_saturated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:59:03.073842+00:00
-- url     : https://prove2.me/submissions/8be7627e-9f2b-4dc7-b9c0-9b2bb6d1f815

import Mathlib.Tactic

theorem solution (d k : Int) (hd : 3 ≤ d) (hk : d ≤ k) :
    2 * (k + d - 1) < d * (k + d - 1) := by
  have : 0 < k + d - 1 := by omega
  nlinarith
