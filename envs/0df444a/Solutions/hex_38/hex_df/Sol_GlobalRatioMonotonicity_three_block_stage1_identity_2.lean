-- Prove2me | solution 2 for GlobalRatioMonotonicity.three_block_stage1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:36:58.145294+00:00
-- url     : https://prove2.me/submissions/5f4a9dee-e914-4cc0-b8c4-7425b83ae677

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (kap a b f g u v w x : Rat) :
    let d1 := a + b
    let Xmain_num := kap * (a * w - f * u)
    let Cmir_num := kap * (a * d1 * (a * x - f * v) + a * (u + v) * (b * f - a * g))
    let X1_num := kap * (d1 * (w + x) - (f + g) * (u + v))
    a * a * X1_num = a * d1 * Xmain_num + Cmir_num := by
  grind
