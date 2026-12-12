-- Prove2me | solution 2 for FiniteFreeRootGaps.hermite_kappa_4_5_strictly_below_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:17:21.246515+00:00
-- url     : https://prove2.me/submissions/b8d95a79-e829-4b1c-b0ed-702c63ac78c9

import Mathlib
theorem solution :
    (4 * 4 * 6 < 10 * 10) ∧ (9 * 10 < 10 * 10) := by
  norm_num
