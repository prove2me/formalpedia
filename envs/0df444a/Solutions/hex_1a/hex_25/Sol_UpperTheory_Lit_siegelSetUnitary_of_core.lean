-- Prove2me | solution 1 for UpperTheory.Lit.siegelSetUnitary_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:56.170832+00:00
-- url     : https://prove2.me/submissions/d6e215e1-ce1a-4e0d-9813-ae2c9f83b8c6

import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaConvergenceOfSiegelSet
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_b2.hex_71.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_PublishedTheoremStatements_SiegelSetUnitaryHolds
import Definitions.hex_54.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_WeilRepresentation_WeilTheta
import Theorems.hex_b2.hex_e4.Thm_PositivityTheory_Prw_siegelCore_holds
import Theorems.hex_37.hex_41.Thm_PositivityTheory_ThKR_siegel_of_core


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
theorem _root_.solution : GlobalTheory.Published.SiegelSetUnitary := PositivityTheory.ThKR.siegel_of_core PositivityTheory.Prw.siegelCore_holds
end UpperTheory.Lit
