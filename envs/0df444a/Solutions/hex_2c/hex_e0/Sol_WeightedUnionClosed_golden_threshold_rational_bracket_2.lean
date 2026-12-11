-- Prove2me | solution 2 for WeightedUnionClosed.golden_threshold_rational_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:43:16.853533+00:00
-- url     : https://prove2.me/submissions/1877bb75-18e3-4573-aaa5-f87863adb5c9

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution :
    5 * (1000000 * 1000000) < (3 * 1000000 - 2 * 381966) * (3 * 1000000 - 2 * 381966) ∧
    (3 * 1000000 - 2 * 381967) * (3 * 1000000 - 2 * 381967) < 5 * (1000000 * 1000000) := by
  decide
