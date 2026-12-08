-- Prove2me | solution 2 for Csg.skirmishK_hide_run_wait
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:55.443802+00:00
-- url     : https://prove2.me/submissions/c9f782c4-dcd2-4fe5-98d0-f53cf86eb57c

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution : skirmishCSG.K .hide .run .wait = PMF.pure .home := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
