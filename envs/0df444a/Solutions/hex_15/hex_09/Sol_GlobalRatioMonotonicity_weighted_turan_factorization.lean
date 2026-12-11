-- Prove2me | solution 1 for GlobalRatioMonotonicity.weighted_turan_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:04:55.365425+00:00
-- url     : https://prove2.me/submissions/71b97ff8-4b42-4de0-8397-b552be564136

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution (m u v c : Rat) :
    deltaExpanded m u v c = deltaFactored m u v c := by
  unfold deltaExpanded deltaFactored; ring
