-- Prove2me | solution 1 for SchmidtHolonomyMatching.T38_strict_beyond_half_all_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:34:58.893568+00:00
-- url     : https://prove2.me/submissions/58f0e3e8-46c3-48be-a88e-3dd6b204c554

import Mathlib
theorem solution (d : Int) (_hd : 2 ≤ d) :
    2 * d > 2 * d - 1 := by
  omega
