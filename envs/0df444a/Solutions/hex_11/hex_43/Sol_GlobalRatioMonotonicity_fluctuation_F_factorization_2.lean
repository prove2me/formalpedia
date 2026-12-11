-- Prove2me | solution 2 for GlobalRatioMonotonicity.fluctuation_F_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:34:54.944659+00:00
-- url     : https://prove2.me/submissions/bc3a81bc-832d-46aa-95ca-5585e2f6562f

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (C P Q : Rat) :
    let cs := 1 - 2 * P
    let ca := 1 - 2 * Q
    let c2s := 1 - 8 * P + 8 * P * P
    let s2s := 4 * P * (1 - P)
    let N := C * c2s + ca * (C * cs - s2s)
    let D := cs + ca
    N - C * D = -4 * P * (2 * C + 1 - 2 * C * P - C * Q + 2 * P * Q - P - 2 * Q) := by
  grind
