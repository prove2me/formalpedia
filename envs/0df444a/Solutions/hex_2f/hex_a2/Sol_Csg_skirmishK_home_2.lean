-- Prove2me | solution 2 for Csg.skirmishK_home
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:45.992243+00:00
-- url     : https://prove2.me/submissions/1c179a89-6a7e-433c-b484-08da2f258632

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution (a1 : SoldierMove) (a2 : SniperMove) :
    skirmishCSG.K .home a1 a2 = PMF.pure .hide := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
