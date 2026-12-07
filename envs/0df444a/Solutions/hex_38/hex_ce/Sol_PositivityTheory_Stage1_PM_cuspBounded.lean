-- Prove2me | solution 1 for PositivityTheory.Stage1.PM.cuspBounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:52.965616+00:00
-- url     : https://prove2.me/submissions/85eff6d7-7418-4dc0-99f0-60acf40b5b0f

import Definitions.hex_fe.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspidalModerateGrowthRapidDecay
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_56.hex_45.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsQuotHeightMulExpInfLe
import Definitions.hex_c3.hex_ea.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_CuspDecaySobolev
import Theorems.hex_45.hex_14.Thm_GlobalTheory_CuspDecay_cuspBounded_of_cuspRapidDecay
import Theorems.hex_61.hex_9b.Thm_GlobalTheory_CuspGeo_cuspDecayBound
import Theorems.hex_c1.hex_fe.Thm_GlobalTheory_Grow_cuspRapidDecay_of_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Stage1 PositivityTheory.Stage1.PM
namespace PositivityTheory.Stage1.PM
theorem _root_.solution : GlobalTheory.Published.CuspBounded :=
  GlobalTheory.CuspDecay.cuspBounded_of_cuspRapidDecay (GlobalTheory.Grow.cuspRapidDecay_of_bound GlobalTheory.CuspGeo.cuspDecayBound)
end PositivityTheory.Stage1.PM
