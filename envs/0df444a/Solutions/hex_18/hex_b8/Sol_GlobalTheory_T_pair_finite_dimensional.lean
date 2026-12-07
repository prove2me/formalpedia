-- Prove2me | solution 1 for GlobalTheory.T.pair_finite_dimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:51:18.451822+00:00
-- url     : https://prove2.me/submissions/d4e83397-6ac5-4e34-8ab3-780e291bd526

import Mathlib
import Definitions.hex_f6.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFiniteDimensional
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_a9.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFiniteDimensionalStatement
import Theorems.hex_45.hex_fd.Thm_GlobalTheory_CompanionTheory_EGlue_pairFD_holds
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.PairFD := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.pairFD_holds | exact GlobalTheory.CompanionTheory.EGlue.pairFD_holds | (intros; apply GlobalTheory.CompanionTheory.EGlue.pairFD_holds <;> assumption)
end _root_.GlobalTheory.T
