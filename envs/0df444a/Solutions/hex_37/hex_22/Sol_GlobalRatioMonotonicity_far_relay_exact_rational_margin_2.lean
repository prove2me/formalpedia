-- Prove2me | solution 2 for GlobalRatioMonotonicity.far_relay_exact_rational_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:38:11.978993+00:00
-- url     : https://prove2.me/submissions/738d01df-eec5-4d0b-9ce1-db8a31d6deba

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution :
    let d1dHi : Rat := 1 + (1 : Rat) / 1000000000000000
    (899 / 1000 : Rat) <
      (19 / 20 : Rat) - d1dHi * ((1 / 20 : Rat) + (1 : Rat) / 1000000000000000000000000000000) -
        (1 / 100000 : Rat) := by
  grind
