-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.modSideUG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:57:49.747689+00:00
-- url     : https://prove2.me/submissions/ac806cfb-e797-46c0-bbf1-8b612a5e50ee

import Definitions.hex_e1.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobalCountOfSplitMode
import Definitions.hex_c5.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocalCountZeroGlobalHolds
import Definitions.hex_0f.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocCntUG
import Definitions.hex_ee.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralClosureRankAndResidueTrdegLe
import Theorems.hex_c8.hex_83.Thm_Formalism_L2_SG_LocalCountModules_localCountUnitGlobal_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution : ModSideUG := Formalism.L2.SG.LocalCountModules.localCountUnitGlobal_holds
end Formalism.L2.SG.LsDatumA
