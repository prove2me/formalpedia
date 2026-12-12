-- Prove2me | solution 2 for FiniteFreeRootGaps.sturm_universal_failure_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:17:34.614691+00:00
-- url     : https://prove2.me/submissions/beb82fe1-35a0-432f-b168-d2ad5af6cb25

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (d : Nat) (hd : 4 ≤ d) :
    80000 * (2 * d + 1) < 98596 * (2 * d) := by
  omega
