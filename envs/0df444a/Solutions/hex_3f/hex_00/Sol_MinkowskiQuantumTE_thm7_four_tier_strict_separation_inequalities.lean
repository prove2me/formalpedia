-- Prove2me | solution 1 for MinkowskiQuantumTE.thm7_four_tier_strict_separation_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:27:57.039531+00:00
-- url     : https://prove2.me/submissions/73d567e7-ebee-431e-8ea6-fc73e1a82646

import Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0

open MinkowskiQuantumTE MinkowskiQuantumTE.ZQ MinkowskiQuantumTE.ZG

theorem solution :
    (1 < 5 ∧ (5 - 3) * (5 - 3) < 8 ∧ 8 < (6 - 3) * (6 - 3)) ∧
    (2 < 9 + 4 ∧ 17 < 81 ∧ 20 < 25) := by
  decide
