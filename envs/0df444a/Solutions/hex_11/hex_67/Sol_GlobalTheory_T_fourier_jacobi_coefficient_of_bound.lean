-- Prove2me | solution 1 for GlobalTheory.T.fourier_jacobi_coefficient_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:33.859477+00:00
-- url     : https://prove2.me/submissions/5cd03c67-01a2-4963-b87c-27f501424aa7

import Mathlib
import Definitions.hex_7f.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiCoefficientOfBound
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_7e.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiCoefficientOfBoundStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b3.hex_67.Thm_GlobalTheory_CompanionTheory_CfFJ_cfFJ_of_pcBound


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
theorem _root_.solution : PcBound → CfFJ := by
  first | exact @GlobalTheory.CompanionTheory.CfFJ.cfFJ_of_pcBound | exact GlobalTheory.CompanionTheory.CfFJ.cfFJ_of_pcBound | (intros; apply GlobalTheory.CompanionTheory.CfFJ.cfFJ_of_pcBound <;> assumption)
end _root_.GlobalTheory.T
