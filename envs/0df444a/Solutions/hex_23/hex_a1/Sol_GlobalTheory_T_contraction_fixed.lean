-- Prove2me | solution 1 for GlobalTheory.T.contraction_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:22:16.135288+00:00
-- url     : https://prove2.me/submissions/764e8cf7-fe2e-4548-8c80-317a13bf31bb

import Mathlib
import Definitions.hex_b7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionFixed
import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_04.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionFixedStatement
import Theorems.hex_3d.hex_6d.Thm_GlobalTheory_CompanionTheory_RepTensor_contrFix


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
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Tail.PExp.ContrFix := by
  first | exact @GlobalTheory.CompanionTheory.RepTensor.contrFix | exact GlobalTheory.CompanionTheory.RepTensor.contrFix | (intros; apply GlobalTheory.CompanionTheory.RepTensor.contrFix <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.F.Tail.PExp
