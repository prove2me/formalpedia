-- Prove2me | solution 1 for GlobalTheory.T.alternative_local_computation_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:20:27.81966+00:00
-- url     : https://prove2.me/submissions/7b3d0311-d834-4f38-b53d-f063a30083c2

import Mathlib
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_1a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponentsStatement
import Theorems.hex_f1.hex_70.Thm_GlobalTheory_CompanionTheory_Jp_jpAlt_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Jp.JpIw → GlobalTheory.CompanionTheory.Jp.JpHgt → GlobalTheory.CompanionTheory.Jp.JpUnif → GlobalTheory.CompanionTheory.Jp.JpCmp → GlobalTheory.CompanionTheory.Jp.JpPos → GlobalTheory.CompanionTheory.Jp.JpCondition := by
  first | exact @GlobalTheory.CompanionTheory.Jp.jpAlt_of_steps | exact GlobalTheory.CompanionTheory.Jp.jpAlt_of_steps | (intros; apply GlobalTheory.CompanionTheory.Jp.jpAlt_of_steps <;> assumption)
end _root_.GlobalTheory.T
