-- Prove2me | solution 1 for Formalism.L2.SG.Closed.StepPinExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:26.127287+00:00
-- url     : https://prove2.me/submissions/a4a670b6-038c-43b0-911f-7f4fc0b55c37

import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_95.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormulaCTHolds
import Definitions.hex_3c.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensAtD
import Definitions.hex_91.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKSD
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_StepPinExistsHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7a.hex_4b.Thm_Formalism_L2_SG_NGPin_stepPinExists_of_place
import Theorems.hex_9b.hex_35.Thm_Formalism_L2_SG_Pf_RootHaarLoc_locRootHaar
import Theorems.hex_d5.hex_b7.Thm_Formalism_L2_SG_RootPatterns_placeHaar_of_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution : Formalism.L2.SG.NGAnalytic.StepPinExists :=
  Formalism.L2.SG.NGPin.stepPinExists_of_place (Formalism.L2.SG.RootPatterns.placeHaar_of_loc Formalism.L2.SG.Pf.RootHaarLoc.locRootHaar)
end Formalism.L2.SG.Closed
