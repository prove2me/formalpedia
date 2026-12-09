-- Prove2me | solution 1 for CirculantCompanionCore.lucas_mod5_step4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:39:36.493701+00:00
-- url     : https://prove2.me/submissions/4ade8fd7-c911-480b-ac2a-b57602d17b86

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6
import Theorems.hex_e4.hex_ea.Thm_CirculantCompanionCore_lucas_four_step

open CirculantCompanionCore

theorem solution (n : Nat) :
    lucas (n + 4) % 5 = (3 * lucas (n + 1) + 2 * lucas n) % 5 := by
  rw [lucas_four_step]
