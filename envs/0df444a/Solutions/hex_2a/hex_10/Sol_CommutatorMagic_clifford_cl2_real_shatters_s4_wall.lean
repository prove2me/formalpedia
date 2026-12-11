-- Prove2me | solution 1 for CommutatorMagic.clifford_cl2_real_shatters_s4_wall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:37:38.703164+00:00
-- url     : https://prove2.me/submissions/a17abf61-7d11-4654-a209-a8f8a71d327d

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    (1 : Int) * 9 * 9 > 9 * 1 * 2 * 2 ∧
    (32 : Int) * 32 - 4 * 64 * 9 = -1280 := by
  decide
