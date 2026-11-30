-- Prove2me | solution 1 for mme_schonhage_pan_direct_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-23T23:06:29.443063+00:00
-- url     : https://prove2.me/submissions/345a5eb8-d414-43b5-9bff-379fe429fa9e

import Theorems.hex_3d.hex_9f.Thm_mme_schonhage_pan_degenerates
import Theorems.hex_18.hex_e7.Thm_mme_degenerates_asymptoticRank_le

open MME

universe u

theorem solution {K : Type u} [Field K] :
    tensorAsymptoticRank
      (TensorObj.bigAdd ![
        MMObj K 1 5 22,
        MMObj K 11 2 5,
        MMObj K 10 11 1]) ≤ 156 := by
  exact mme_degenerates_asymptoticRank_le mme_schonhage_pan_degenerates
