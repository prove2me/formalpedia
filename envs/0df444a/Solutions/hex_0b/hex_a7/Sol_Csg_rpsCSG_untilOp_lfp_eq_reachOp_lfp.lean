-- Prove2me | solution 1 for Csg.rpsCSG_untilOp_lfp_eq_reachOp_lfp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:41:21.905158+00:00
-- url     : https://prove2.me/submissions/d4a24765-e478-4e42-b1b8-ccc989b7b378

import Definitions.hex_85.hex_f2.Def_Csg_UntilOp
import Definitions.hex_1f.hex_0d.Def_Csg_RockPaperScissorsLfp
import Definitions.hex_43.hex_64.Def_Csg_RockPaperScissorsUntil
import Theorems.hex_3d.hex_76.Thm_Csg_rpsCSG_untilOp_lfp_eq
import Theorems.hex_24.hex_fc.Thm_Csg_rpsCSG_reachOp_lfp_eq


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    (rpsCSG.untilOp rpsSafeNotWin1 rpsGoalWin2 rpsR_zero).lfp =
      (rpsCSG.reachOp rpsGoalWin2 rpsR_zero).lfp := by
  rw [rpsCSG_untilOp_lfp_eq, rpsCSG_reachOp_lfp_eq]
end Csg
