-- Prove2me | solution 1 for CommutatorEuler.s4_threshold_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:17:41.102088+00:00
-- url     : https://prove2.me/submissions/ac86b945-af2c-4119-838a-f7f602bcc5a3

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution :
    (2 * 81 < 9 * 4 * 5) ∧
    (3 * 225 < 9 * 16 * 5) ∧
    (3 * 9 > 9 * 1 * 2) ∧
    ((16 : Int) * 16 - 4 * 9 * 32 / 3 = -128) := by
  decide
