-- Prove2me | solution 1 for PositivityTheory.jumpWindows.smooth_vectors_regular_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:23.973762+00:00
-- url     : https://prove2.me/submissions/e210aefe-1550-4893-a426-384f8827e539

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_57.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RtMulApply
import Definitions.hex_2b.hex_f7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SmoothVectorsRegularRepresentation
import Theorems.hex_75.hex_87.Thm_GlobalTheory_CompanionTheory_SmoReg_g5b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.jumpWindows
namespace PositivityTheory.jumpWindows
theorem _root_.solution : S2 → G0 → G5b :=
  GlobalTheory.CompanionTheory.SmoReg.g5b
end PositivityTheory.jumpWindows
