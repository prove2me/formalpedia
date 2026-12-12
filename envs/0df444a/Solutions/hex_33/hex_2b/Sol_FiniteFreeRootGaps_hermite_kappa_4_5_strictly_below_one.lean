-- Prove2me | solution 1 for FiniteFreeRootGaps.hermite_kappa_4_5_strictly_below_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:17:18.082907+00:00
-- url     : https://prove2.me/submissions/b171bacf-78e0-40de-bdb5-f3f600cb9b02

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution :
    (4 * 4 * 6 < 10 * 10) ∧ (9 * 10 < 10 * 10) := by
  decide
