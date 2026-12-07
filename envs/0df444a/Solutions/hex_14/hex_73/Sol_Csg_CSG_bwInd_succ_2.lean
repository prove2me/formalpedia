-- Prove2me | solution 2 for Csg.CSG.bwInd_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:17.501093+00:00
-- url     : https://prove2.me/submissions/482e56be-d5e0-46d6-9af3-f63386f48b71

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Definitions.hex_b1.hex_aa.Def_Csg_BackwardInduction
set_option autoImplicit true
open Csg
open Csg.CSG
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq A1] [DecidableEq A2]
variable (C : CSG S A1 A2)
theorem solution (rFin : S → ℝ) (n : ℕ) (s : S) :
    C.bwInd rFin (n + 1) s = C.stageValue s (C.bwInd rFin n) := by 
  rfl
