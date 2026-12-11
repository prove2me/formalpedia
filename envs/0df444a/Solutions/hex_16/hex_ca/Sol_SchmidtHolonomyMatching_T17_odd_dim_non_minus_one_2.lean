-- Prove2me | solution 2 for SchmidtHolonomyMatching.T17_odd_dim_non_minus_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:36:32.519448+00:00
-- url     : https://prove2.me/submissions/db4cf0b0-15c8-4918-8641-e32d5541a199

import Mathlib.Tactic

theorem solution (k m : Int) (hm : 2 * m ≤ 2 * k + 1) :
    2 * m < 2 * k + 1 := by omega
