-- Prove2me | solution 1 for WeightedUnionClosed.golden_threshold_rational_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:43:03.526546+00:00
-- url     : https://prove2.me/submissions/aea83da8-9d53-4e07-b4f2-b42c09f39991

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution :
    5 * (1000000 * 1000000) < (3 * 1000000 - 2 * 381966) * (3 * 1000000 - 2 * 381966) ∧
    (3 * 1000000 - 2 * 381967) * (3 * 1000000 - 2 * 381967) < 5 * (1000000 * 1000000) := by
  decide +kernel
