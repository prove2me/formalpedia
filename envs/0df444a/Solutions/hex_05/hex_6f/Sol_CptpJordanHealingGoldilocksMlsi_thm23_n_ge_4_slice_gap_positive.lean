-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm23_n_ge_4_slice_gap_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:05:32.636739+00:00
-- url     : https://prove2.me/submissions/3aafd84b-ba87-484f-80c0-92a8df452cb8

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (e q c d : Int)
    (he : e < q) (hc : c < d) :
    (q - e) * (d - c) > 0 := by
  exact Int.mul_pos (by omega) (by omega)
