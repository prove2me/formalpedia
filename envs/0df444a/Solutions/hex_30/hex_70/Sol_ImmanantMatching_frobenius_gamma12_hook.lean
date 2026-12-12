-- Prove2me | solution 1 for ImmanantMatching.frobenius_gamma12_hook
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:01:49.827864+00:00
-- url     : https://prove2.me/submissions/5966a005-0ec1-4b99-b2c7-3a5f00b8ac2c

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (N r : Int) :
    let n := N + 1
    let twoC1 := n * (2 * r - N)
    let sixC2 := r * (r + 1) * (2 * r + 1) + (N - r) * (N - r + 1) * (2 * (N - r) + 1)
    (-twoC1 * N = (N - 2 * r) * (n * (n - 1))) ∧
      ((twoC1 ^ 2 - 2 * sixC2 + 4 * n * (n - 1)) * N * (N - 1) =
        ((N - 2 * r) ^ 2 - N) * (n * (n - 1) * (n - 2) * (n - 3))) := by
  dsimp only
  grind
