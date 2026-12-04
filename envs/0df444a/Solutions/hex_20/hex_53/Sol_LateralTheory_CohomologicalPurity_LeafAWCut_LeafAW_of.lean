-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafAWCut.LeafAW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:51:33.555494+00:00
-- url     : https://prove2.me/submissions/daac4814-f6b4-4743-a1fb-5e3cfb08d269

import Definitions.hex_f4.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCut
import Definitions.hex_51.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutTw
import Definitions.hex_79.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutFin
import Theorems.hex_a6.hex_a9.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_twSec
import Theorems.hex_02.hex_bf.Thm_LateralTheory_CohomologicalPurity_LeafAWCut_goal_of
import Theorems.hex_0f.hex_b0.Thm_LateralTheory_E_CupProductRingLaws_goal_of
import Theorems.hex_09.hex_42.Thm_LateralTheory_E_E8_goal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace LateralTheory.CohomologicalPurity.LeafAWCut
theorem _root_.solution : LateralTheory.CohomologicalPurity.LeafAW :=
  LateralTheory.CohomologicalPurity.LeafAWCut.goal_of LateralTheory.CohomologicalPurity.LeafAWCutTw.twSec
end LateralTheory.CohomologicalPurity.LeafAWCut
