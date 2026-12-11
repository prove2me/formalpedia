-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm11_n3_goldilocks_perfect_square_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:02:34.337246+00:00
-- url     : https://prove2.me/submissions/f3889b32-6667-4d23-b1e0-80b1b2728e9b

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    discQ2 (-23) 66 = (9 * 66) * (9 * 66) ∧ fQ2 (-23) 66 12 11 = 0 := by
  decide
