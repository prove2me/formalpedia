-- Prove2me | solution 1 for ImmanantMatching.frobenius_gamma12_twoCol
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:01:38.155551+00:00
-- url     : https://prove2.me/submissions/3142496f-989f-40f8-bc84-854e3aea258d

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (n : Int) :
    let twoC1 := -((n - 1) * (n - 4))
    let sixC2 := (n - 3) * (n - 2) * (2 * n - 5) + 6
    (-twoC1 * n = (n - 4) * (n * (n - 1))) ∧
      (twoC1 ^ 2 - 2 * sixC2 + 4 * n * (n - 1) =
        ((n - 6) ^ 2 + (n - 4)) * (n - 1) * (n - 2)) := by
  dsimp only
  grind
