-- Prove2me | solution 1 for GlobalRatioMonotonicity.far_relay_exact_rational_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:30:47.247829+00:00
-- url     : https://prove2.me/submissions/8f32c1c3-d1dc-4734-b504-0d19e93a2e39

import Mathlib

theorem solution :
    let d1dHi : Rat := 1 + (1 : Rat) / 1000000000000000
    (899 / 1000 : Rat) <
      (19 / 20 : Rat) - d1dHi * ((1 / 20 : Rat) + (1 : Rat) / 1000000000000000000000000000000) -
        (1 / 100000 : Rat) := by
  intro d1dHi
  simp only [d1dHi]
  norm_num
