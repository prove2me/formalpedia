-- Prove2me | solution 1 for FiniteFreeRootGaps.degree5_counterexample_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:17:01.304136+00:00
-- url     : https://prove2.me/submissions/fd3cb449-d919-4f39-aa25-af95f02b3aa5

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution :
    (2 * 4 * 120 + 36 * 25 = 60 * 31) ∧
    (25 * 2 - 31 = 19) ∧
    (3 * 3 * 2 < 19) := by
  decide
