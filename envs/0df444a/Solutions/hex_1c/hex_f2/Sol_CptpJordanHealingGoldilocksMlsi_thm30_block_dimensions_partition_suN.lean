-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm30_block_dimensions_partition_suN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:03:50.74402+00:00
-- url     : https://prove2.me/submissions/8d068c90-8dc8-4ae3-a569-7bfb168d993d

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N : Int) :
    1 + 2 * (N - 1) + (N * N - 2 * N) = N * N - 1 := by
  have : N * N = N * N := rfl
  omega
