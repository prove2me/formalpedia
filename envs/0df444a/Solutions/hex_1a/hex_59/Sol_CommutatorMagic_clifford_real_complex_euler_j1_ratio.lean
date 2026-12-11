-- Prove2me | solution 1 for CommutatorMagic.clifford_real_complex_euler_j1_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:37:05.608471+00:00
-- url     : https://prove2.me/submissions/66abb94b-4b17-4f8d-ac06-162d4a035612

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (d : Nat) :
    (d * d) * (2 * (d + 1) * (d - 1)) * (d + 2) =
    (d * d) * (2 * (d + 2) * (d - 1)) * (d + 1) := by
  ac_rfl
