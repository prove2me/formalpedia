-- Prove2me | solution 1 for Csg.rpsCSG_untilOp_lfp_initial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:41:25.786809+00:00
-- url     : https://prove2.me/submissions/76918460-86f9-4459-bf53-50c431e62de8

import Definitions.hex_85.hex_f2.Def_Csg_UntilOp
import Definitions.hex_1f.hex_0d.Def_Csg_RockPaperScissorsLfp
import Definitions.hex_43.hex_64.Def_Csg_RockPaperScissorsUntil
import Theorems.hex_3d.hex_76.Thm_Csg_rpsCSG_untilOp_lfp_eq
import Theorems.hex_6d.hex_08.Thm_Csg_CSG_bwInd_zero
import Theorems.hex_58.hex_9f.Thm_Csg_CSG_reachBounded_zero
attribute [local simp] Csg.CSG.bwInd_zero
attribute [local simp] Csg.CSG.reachBounded_zero



set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    ((rpsCSG.untilOp rpsSafeNotWin1 rpsGoalWin2 rpsR_zero).lfp RPSState.initial : ℝ) = 1 / 2 := by
  rw [rpsCSG_untilOp_lfp_eq]
  simp [rpsVStar]
end Csg
