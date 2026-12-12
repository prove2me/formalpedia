-- Prove2me | solution 1 for IntervalOrderBalance.height3_helly_split_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:26:03.478626+00:00
-- url     : https://prove2.me/submissions/9cadf91c-7217-422b-a53a-61a460ba9669

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (m tStar s : Nat)
    (ht_lo : 2 ≤ tStar) (_ht_hi : tStar ≤ m - 1) (hm : 4 * s + 4 ≤ m) :
    2 * s + 2 ≤ m - tStar ∨ 2 * s + 2 ≤ tStar - 1 := by
  omega
