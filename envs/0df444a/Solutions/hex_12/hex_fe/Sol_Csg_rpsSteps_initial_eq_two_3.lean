-- Prove2me | solution 3 for Csg.rpsSteps_initial_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:54.845782+00:00
-- url     : https://prove2.me/submissions/c75b40ab-8379-46d9-8905-1532e779d3c9

import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Definitions.hex_24.hex_ae.Def_Csg_RewardUntilCertificate
import Definitions.hex_03.hex_13.Def_Csg_RockPaperScissorsSteps
set_option autoImplicit true
open Csg
theorem solution : rpsSteps RPSState.initial = 2 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rpsSteps; try unfold RPSState.initial; first | rfl | ring | abel | norm_num | simp_all | grind)
