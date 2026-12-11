-- Prove2me | solution 1 for CommutatorMagic.d4_two_projection_crystal_to_finite_beta_splitting
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:42:05.618131+00:00
-- url     : https://prove2.me/submissions/4cd1ae49-928e-43f1-b30e-cab2e339e080

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    (12 : Int) * 12 - 4 * 36 * 1 = 0 ∧
    (16 : Int) * 16 - 4 * 60 * 1 = 16 ∧
    (20 : Int) * 20 - 4 * 90 * 1 = 40 ∧
    (56 : Int) * 56 - 4 * 189 * 4 = 112 := by
  decide
