-- Prove2me | solution 1 for GlobalRatioMonotonicity.wronskian_pair_antisym
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:04:56.439585+00:00
-- url     : https://prove2.me/submissions/f66b4c60-8a26-455a-87da-f7c7911882c7

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution (am an bm bn Gmn : Rat) :
    2 * (am * bn * Gmn + an * bm * (-Gmn)) = (am * bn - an * bm) * (2 * Gmn) := by ring
