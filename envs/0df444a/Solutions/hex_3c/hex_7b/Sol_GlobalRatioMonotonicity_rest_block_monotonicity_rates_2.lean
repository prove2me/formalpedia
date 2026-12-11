-- Prove2me | solution 2 for GlobalRatioMonotonicity.rest_block_monotonicity_rates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:38:45.351778+00:00
-- url     : https://prove2.me/submissions/73742a94-0ca2-4d47-91c7-b6436342279e

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution :
    let beta0 : Rat := 1000 / 9
    let c0 : Rat := 7 / 10
    let v0 : Rat := 159 / 500
    c0 * c0 < 1 / 2 ∧
    (11 / 2 : Rat) / beta0 < 2 * c0 * v0 ∧
    (1 / 10 : Rat) < 1 / 9 ∧
    (7 : Rat) / beta0 < (8 / 3 : Rat) * c0 := by
  grind
