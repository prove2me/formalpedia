-- Prove2me | solution 1 for CommutatorEuler.weyl_ratio_j5_j6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:16:22.697201+00:00
-- url     : https://prove2.me/submissions/4c9702a0-634d-44ff-9e3e-b38f97f0bc56

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d : Int) :
    ((d + 2) * (6 * (d * d * (d - 9) * (d - 3) * (d - 3) * (d - 2) * (d - 2) * (d - 1) * (d - 1) * (d + 1))) =
     6 * (d - 3) * (d * d * (d - 9) * (d - 3) * (d - 2) * (d - 2) * (d - 1) * (d - 1) * (d + 1) * (d + 2))) ∧
    ((d + 2) * (7 * (d * d * (d - 11) * (d - 4) * (d - 4) * (d - 3) * (d - 3) * (d - 2) * (d - 2) * (d - 1) * (d - 1) * (d + 1))) =
     7 * (d - 4) * (d * d * (d - 11) * (d - 4) * (d - 3) * (d - 3) * (d - 2) * (d - 2) * (d - 1) * (d - 1) * (d + 1) * (d + 2))) := by
  constructor
  · ac_rfl
  · ac_rfl
