-- Prove2me | solution 2 for GlobalRatioMonotonicity.wronskian_pair_antisym
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:33:07.417834+00:00
-- url     : https://prove2.me/submissions/f4cf265c-4b1a-492b-a21b-606a5b5c32c9

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (am an bm bn Gmn : Rat) :
    2 * (am * bn * Gmn + an * bm * (-Gmn)) = (am * bn - an * bm) * (2 * Gmn) := by
  grind
