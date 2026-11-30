-- Prove2me | solution 1 for GlobalTheory.T.standard_blocks_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:15.085804+00:00
-- url     : https://prove2.me/submissions/430cacbb-7d9a-4d04-8515-a312d6f8e75a

import Mathlib
import Definitions.hex_fe.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksExponent
import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_fb.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksExponentStatement
import Theorems.hex_17.hex_75.Thm_GlobalTheory_CompanionTheory_StandardBlocks_stdBridge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.PExp
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.F.Tail.PExp
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Tail.PExp.StdBridge := by
  first | exact @GlobalTheory.CompanionTheory.StandardBlocks.stdBridge | exact GlobalTheory.CompanionTheory.StandardBlocks.stdBridge | (intros; apply GlobalTheory.CompanionTheory.StandardBlocks.stdBridge <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.F.Tail.PExp
