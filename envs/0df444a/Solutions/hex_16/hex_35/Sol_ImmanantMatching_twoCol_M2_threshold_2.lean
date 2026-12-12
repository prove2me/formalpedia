-- Prove2me | solution 2 for ImmanantMatching.twoCol_M2_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:00:29.315658+00:00
-- url     : https://prove2.me/submissions/4fc0b59a-86dd-4bb9-81b0-a104abfbfdf7

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_74.hex_ad.Thm_ImmanantMatching_twoCol_M2_discriminant

open ImmanantMatching

theorem solution (n : Int) (_hn : n ≥ 4) :
    (n - 4) ^ 2 * (n - 3) ≥ n * ((n - 6) ^ 2 + (n - 4)) ↔ n ≥ 6 := by
  have h := twoCol_M2_discriminant n
  omega
