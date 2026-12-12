-- Prove2me | solution 1 for FiniteFreeRootGaps.sturm_universal_failure_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:15:51.002669+00:00
-- url     : https://prove2.me/submissions/ae386838-04c8-4e8b-8143-0756917da18f

import Mathlib
theorem solution (d : Nat) (hd : 4 ≤ d) :
    80000 * (2 * d + 1) < 98596 * (2 * d) := by
  omega
