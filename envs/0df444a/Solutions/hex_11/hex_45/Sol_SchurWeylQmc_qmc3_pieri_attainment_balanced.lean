-- Prove2me | solution 1 for SchurWeylQmc.qmc3_pieri_attainment_balanced
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:09:38.682573+00:00
-- url     : https://prove2.me/submissions/6ead70ba-85b3-4285-85ed-86f8edaa4ec8

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (a b : Int) :
    qmc3Gain2 b (a - b) 0 b 0 0 b b (a - b) = 2 * a := by
  unfold qmc3Gain2 c2_3; grind
