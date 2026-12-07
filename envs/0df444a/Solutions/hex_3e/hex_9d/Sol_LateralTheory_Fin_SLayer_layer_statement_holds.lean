-- Prove2me | solution 1 for LateralTheory.Fin.SLayer.layer_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:45.170036+00:00
-- url     : https://prove2.me/submissions/a268171a-3897-4ee2-9647-675a5a0f1a78

import Definitions.hex_94.hex_52.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SLayerCut
import Definitions.hex_27.hex_1e.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSLayer
import Theorems.hex_2b.hex_39.Thm_LateralTheory_Q_SLayerCut_goal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SLayer
namespace LateralTheory.Fin.SLayer
theorem _root_.solution : UpperTheory.V.ZK.SLayer := by
  apply LateralTheory.Q.SLayerCut.goal_of
end LateralTheory.Fin.SLayer
