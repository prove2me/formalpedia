-- Prove2me | solution 1 for GlobalRatioMonotonicity.fluctuation_F_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:24:08.427339+00:00
-- url     : https://prove2.me/submissions/0c8c1a54-98db-4961-8746-4f69432b44d2

import Mathlib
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
  intro cs ca c2s s2s N D
  simp only [cs, ca, c2s, s2s, N, D]
  ring
