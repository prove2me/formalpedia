-- Prove2me | solution 2 for Csg.rpsSteps_initial_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:46.275698+00:00
-- url     : https://prove2.me/submissions/600a21a2-c298-404f-a912-78ee5fbb56f9

import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Definitions.hex_24.hex_ae.Def_Csg_RewardUntilCertificate
import Definitions.hex_03.hex_13.Def_Csg_RockPaperScissorsSteps
set_option autoImplicit true
open Csg
theorem solution : rpsSteps RPSState.initial = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
