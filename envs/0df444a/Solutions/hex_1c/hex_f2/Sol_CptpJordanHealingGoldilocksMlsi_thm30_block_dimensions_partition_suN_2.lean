-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm30_block_dimensions_partition_suN
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:07:13.659662+00:00
-- url     : https://prove2.me/submissions/29fda04a-0001-4c3c-8bdb-df455f30477f

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N : Int) :
    1 + 2 * (N - 1) + (N * N - 2 * N) = N * N - 1 := by
  omega
