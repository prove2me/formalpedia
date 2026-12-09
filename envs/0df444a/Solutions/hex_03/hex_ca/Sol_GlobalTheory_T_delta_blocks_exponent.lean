-- Prove2me | solution 1 for GlobalTheory.T.delta_blocks_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:03:32.895528+00:00
-- url     : https://prove2.me/submissions/7dd9a416-ed17-44a0-9777-ed36e54090e0

import Mathlib
import Definitions.hex_d2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlocksExponent
import Mathlib
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_f7.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlocksExponentStatement
import Theorems.hex_f6.hex_19.Thm_GlobalTheory_CompanionTheory_DlBridgeAt_dlBridge
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Tail.PExp.DlBridge := by
  first | exact @GlobalTheory.CompanionTheory.DlBridgeAt.dlBridge | exact GlobalTheory.CompanionTheory.DlBridgeAt.dlBridge | (intros; apply GlobalTheory.CompanionTheory.DlBridgeAt.dlBridge <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.F.Tail.PExp
