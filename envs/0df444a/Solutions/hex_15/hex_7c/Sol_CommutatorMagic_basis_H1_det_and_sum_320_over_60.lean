-- Prove2me | solution 1 for CommutatorMagic.basis_H1_det_and_sum_320_over_60
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:43:12.508956+00:00
-- url     : https://prove2.me/submissions/3ee321bc-34a2-49e1-ba85-e8076d9ed6b6

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    (3 : Int) * (1 - 2) = -3 ∧
    (3 : Int) + 6 + 12 + 3 + 6 + 4 + 6 + 20 = 60 ∧
    (0 : Int) + 6 * 4 + 12 * 1 + 3 * 16 + 6 * 4 + 4 * 8 + 6 * 0 + 20 * 9 = 320 ∧
    (15 : Int) * 320 * 4 - 64 * 60 * 4 = 64 * 60 := by
  decide
