-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_holomorphy_of_heights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:19:15.016464+00:00
-- url     : https://prove2.me/submissions/cfdd0d36-90aa-4ace-a12e-ae98a470fed8

import Mathlib
import Definitions.hex_ba.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHolomorphyOfHeights
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_2b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHolomorphyOfHeightsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_57.hex_24.Thm_GlobalTheory_CompanionTheory_EisHolFam_eisHol_of_htExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HtExist → EisHol := by
  first | exact @GlobalTheory.CompanionTheory.EisHolFam.eisHol_of_htExist | exact GlobalTheory.CompanionTheory.EisHolFam.eisHol_of_htExist | (intros; apply GlobalTheory.CompanionTheory.EisHolFam.eisHol_of_htExist <;> assumption)
end _root_.GlobalTheory.T
