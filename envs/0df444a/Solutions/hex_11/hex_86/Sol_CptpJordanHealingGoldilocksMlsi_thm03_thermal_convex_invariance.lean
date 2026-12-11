-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm03_thermal_convex_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:00:30.030545+00:00
-- url     : https://prove2.me/submissions/f8b5216b-a891-42d3-942e-e170d25a79bc

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N gd gu : Int) :
    gd * (4 + 2 * (N - 2)) + gu * (4 * (N - 1) - 2 * (N - 2)) = 2 * N * (gd + gu) ∧
    gd * (2 + (N - 2)) + gu * (2 * (N - 1) - (N - 2)) = N * (gd + gu) ∧
    gd * (4 - 2) + gu * (0 + 2) = 2 * (gd + gu) := by
  grind
