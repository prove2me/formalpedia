-- Prove2me | solution 1 for GlobalTheory.T.local_density_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:03:34.422586+00:00
-- url     : https://prove2.me/submissions/e7205578-1e4b-459f-9eba-7abf139d4599

import Mathlib
import Definitions.hex_85.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityFormula
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_29.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityFormulaStatement
import Theorems.hex_8e.hex_20.Thm_GlobalTheory_CompanionTheory_SW_RankOne_dens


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
theorem _root_.solution : Dens := by
  first | exact @GlobalTheory.CompanionTheory.SW.RankOne.dens | exact GlobalTheory.CompanionTheory.SW.RankOne.dens | (intros; apply GlobalTheory.CompanionTheory.SW.RankOne.dens <;> assumption)
end _root_.GlobalTheory.T
