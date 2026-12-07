-- Prove2me | solution 1 for GlobalTheory.T.tate_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:54.212641+00:00
-- url     : https://prove2.me/submissions/98367b9b-6da2-4c0a-8961-2a82616d96a5

import Mathlib
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_0d.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormulaStatement
import Theorems.hex_d7.hex_6a.Thm_GlobalTheory_CompanionTheory_TateRes_tate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Base1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Tate := by
  first | exact @GlobalTheory.CompanionTheory.TateRes.tate | exact GlobalTheory.CompanionTheory.TateRes.tate | (intros; apply GlobalTheory.CompanionTheory.TateRes.tate <;> assumption)
end _root_.GlobalTheory.T
