-- Prove2me | solution 2 for GlobalTheory.T.localHaarMeasures_pullback_realGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:27:43.065702+00:00
-- url     : https://prove2.me/submissions/9eec14fe-ed2f-4c2e-8128-c7ea88c08d59

import Mathlib
import Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroup
import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_3a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroupStatement
import Theorems.hex_55.hex_b2.Thm_GlobalTheory_PullbackComparison_pullC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.TypeAsm.PullC := by
  first | exact @GlobalTheory.PullbackComparison.pullC_holds | exact GlobalTheory.PullbackComparison.pullC_holds | (intros; apply GlobalTheory.PullbackComparison.pullC_holds <;> assumption)
end _root_.GlobalTheory.T
