-- Prove2me | solution 1 for GlobalTheory.T.sobolev_integration_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:21:45.42813+00:00
-- url     : https://prove2.me/submissions/aee89df2-5d79-4fae-82d3-41c3edeb004e

import Mathlib
import Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_39.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByPartsStatement
import Theorems.hex_e0.hex_e8.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_ibpSob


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
theorem _root_.solution : PositivityTheory.RgBcC.Fc.IbpSob := by
  first | exact @GlobalTheory.CompanionTheory.FcCalc.Ibp.ibpSob | exact GlobalTheory.CompanionTheory.FcCalc.Ibp.ibpSob | (intros; apply GlobalTheory.CompanionTheory.FcCalc.Ibp.ibpSob <;> assumption)
end _root_.GlobalTheory.T
