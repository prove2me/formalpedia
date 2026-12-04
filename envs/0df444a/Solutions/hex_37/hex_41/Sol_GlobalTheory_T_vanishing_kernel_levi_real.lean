-- Prove2me | solution 1 for GlobalTheory.T.vanishing_kernel_levi_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:07:55.416482+00:00
-- url     : https://prove2.me/submissions/da86637c-72c7-44c0-b818-14072ff2802e

import Mathlib
import Definitions.hex_b2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanishingKernelLeviReal
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_9c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanishingKernelLeviRealStatement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_cc.hex_b5.Thm_GlobalTheory_CompanionTheory_KostL_vanKL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgBcC.RealD.VanKL := by
  first | exact @GlobalTheory.CompanionTheory.KostL.vanKL | exact GlobalTheory.CompanionTheory.KostL.vanKL | (intros; apply GlobalTheory.CompanionTheory.KostL.vanKL <;> assumption)
end _root_.GlobalTheory.T
