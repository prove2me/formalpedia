-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm32_K2_zeno_approach_from_above
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:38:10.039258+00:00
-- url     : https://prove2.me/submissions/c899c5fc-17b9-4cd3-bb05-f0d383755308

import Mathlib

theorem solution (g h : Int) :
    let k := 1 - h * h
    let pk2 := 16 * g * k * k * k
             - 4 * (6 * g * g + 8 * g + 1) * k * k
             + 4 * (2 * g * g * g + 9 * g * g + 6 * g + 1) * k
             - (2 * g + 1) * (2 * g + 1) * (2 * g + 1)
             + 4 * h * h * (g - 1) * (g - 1) * (2 * g + 3 - 4 * k)
    pk2 = -8 * h * h * (1 + h * h) * g * g
        + (2 + 8 * h * h - 16 * h * h * h * h - 16 * h * h * h * h * h * h) * g
        + (12 * h * h * h * h - 1) := by
  intro k pk2
  simp only [k, pk2]; ring
