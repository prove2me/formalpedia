-- Prove2me | solution 1 for UpperTheory.Lit.weilThetaConvergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:01:44.493971+00:00
-- url     : https://prove2.me/submissions/6d12f2c1-bc87-4a2e-93b3-2b27b191aa69

import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaConvergenceOfSiegelSet
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_b2.hex_71.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_PublishedTheoremStatements_SiegelSetUnitaryHolds
import Definitions.hex_54.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_WeilRepresentation_WeilTheta
import Theorems.hex_1a.hex_25.Thm_UpperTheory_Lit_siegelSetUnitary_of_core
import Theorems.hex_a9.hex_70.Thm_GlobalTheory_WeilThetaConv_weilThetaConvergence_of_siegelSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution : GlobalTheory.Published.WeilThetaConvergence :=
  GlobalTheory.WeilThetaConv.weilThetaConvergence_of_siegelSet siegelSetUnitary_of_core
end UpperTheory.Lit
