-- Prove2me | solution 1 for PositivityTheory.jumpWindows.finite_part_of_meet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:58:11.612943+00:00
-- url     : https://prove2.me/submissions/846abee1-b381-4236-9d64-50930ff27021

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_19.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfToL2MemIrreducible
import Definitions.hex_cd.hex_39.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FinitePartOfMeet
import Theorems.hex_4d.hex_25.Thm_GlobalTheory_CompanionTheory_FinitePart_g14_of_meet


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
theorem _root_.solution : Meet → CuspidalIrreducibleSubrep :=
  GlobalTheory.CompanionTheory.FinitePart.g14_of_meet
end PositivityTheory.jumpWindows
