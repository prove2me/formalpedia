-- Prove2me | solution 1 for CommutatorEuler.weyl_ratio_j3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:15:54.945058+00:00
-- url     : https://prove2.me/submissions/e8bdfe73-1581-433f-be70-ecddd8f94e8a

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d : Int) :
    (d + 2) * (4 * (d * d * (d - 5) * (d - 1) * (d - 1) * (d + 1))) =
    4 * (d - 1) * (d * d * (d - 5) * (d - 1) * (d + 1) * (d + 2)) := by
  ac_rfl
