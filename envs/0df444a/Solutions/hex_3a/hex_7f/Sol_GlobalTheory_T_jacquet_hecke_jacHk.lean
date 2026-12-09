-- Prove2me | solution 1 for GlobalTheory.T.jacquet_hecke_jacHk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:04:10.619803+00:00
-- url     : https://prove2.me/submissions/ffe9945d-8716-4481-a793-4244ec33e528

import Mathlib
import Definitions.hex_b4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkFiber
import Definitions.hex_5b.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PExpbSt
import Definitions.hex_ae.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkFiberStatement
import Theorems.hex_59.hex_a3.Thm_GlobalTheory_CompanionTheory_IwJac_jacHk
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.BcB.F.Tail.BS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : JacHk := by
  first | exact @GlobalTheory.CompanionTheory.IwJac.jacHk | exact GlobalTheory.CompanionTheory.IwJac.jacHk | (intros; apply GlobalTheory.CompanionTheory.IwJac.jacHk <;> assumption)
end _root_.GlobalTheory.T
