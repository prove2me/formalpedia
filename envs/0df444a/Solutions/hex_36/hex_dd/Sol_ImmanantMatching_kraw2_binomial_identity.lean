-- Prove2me | solution 1 for ImmanantMatching.kraw2_binomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:58:09.231419+00:00
-- url     : https://prove2.me/submissions/90b8fac6-66c6-4f49-8421-17eaa0e71fc7

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (N k : Int) :
    (N - k) * (N - k - 1) - 2 * k * (N - k) + k * (k - 1) = kraw2Scaled N k := by
  unfold kraw2Scaled
  grind
