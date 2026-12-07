-- Prove2me | solution 1 for PositivityTheory.ThKF0.evaluation_at_zero_and_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:17:17.173972+00:00
-- url     : https://prove2.me/submissions/f0a116fd-af97-4271-a306-355f390deefe

import Definitions.hex_45.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvZero
import Definitions.hex_b9.hex_bb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaEvaluationZeroCone
import Theorems.hex_ef.hex_e5.Thm_PositivityTheory_ThKF0_evCone
import Theorems.hex_eb.hex_c1.Thm_PositivityTheory_ThKF0_evZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.ThKF0
theorem _root_.solution : GlobalTheory.ThK.EvZero ∧ GlobalTheory.ThK.EvCone := ⟨PositivityTheory.ThKF0.evZero, PositivityTheory.ThKF0.evCone⟩
end PositivityTheory.ThKF0
