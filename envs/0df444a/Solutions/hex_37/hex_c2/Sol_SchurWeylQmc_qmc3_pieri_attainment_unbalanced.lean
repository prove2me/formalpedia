-- Prove2me | solution 1 for SchurWeylQmc.qmc3_pieri_attainment_unbalanced
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:09:55.571539+00:00
-- url     : https://prove2.me/submissions/51fc20ce-a438-45df-9c59-7bb8f0624b74

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (a b : Int) :
    qmc3Gain2 (a - b) b 0 b 0 0 (a - b) b b = 4 * b := by
  unfold qmc3Gain2 c2_3; grind
