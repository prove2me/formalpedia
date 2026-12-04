-- Prove2me | solution 1 for GlobalTheory.T.character_level_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:20:37.533414+00:00
-- url     : https://prove2.me/submissions/d66215ee-12ee-4532-b6bb-1182c6729b88

import Mathlib
import Definitions.hex_2c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterLevelFormula
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_ea.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterLevelFormulaStatement
import Theorems.hex_d1.hex_f9.Thm_GlobalTheory_CompanionTheory_GunrLev_psiLev_holds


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.PsiLev := by
  first | exact @GlobalTheory.CompanionTheory.GunrLev.psiLev_holds | exact GlobalTheory.CompanionTheory.GunrLev.psiLev_holds | (intros; apply GlobalTheory.CompanionTheory.GunrLev.psiLev_holds <;> assumption)
end _root_.GlobalTheory.T
