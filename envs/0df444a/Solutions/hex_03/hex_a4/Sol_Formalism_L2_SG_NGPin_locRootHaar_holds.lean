-- Prove2me | solution 1 for Formalism.L2.SG.NGPin.locRootHaar_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:49:40.27764+00:00
-- url     : https://prove2.me/submissions/ada92bbb-4bb3-40e8-b9ba-a3f0b7de03ac

import Mathlib
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_9b.hex_35.Thm_Formalism_L2_SG_Pf_RootHaarLoc_locRootHaar
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGPin
namespace Formalism.L2.SG.NGPin
theorem _root_.solution : LocRootHaar :=
  fun k r hk z z' h1 h2 h3 h4 p g₀ hg hZ => Formalism.L2.SG.Pf.RootHaarLoc.locRootHaar k r hk z z' h1 h2 h3 h4 p g₀ hg hZ
end Formalism.L2.SG.NGPin
