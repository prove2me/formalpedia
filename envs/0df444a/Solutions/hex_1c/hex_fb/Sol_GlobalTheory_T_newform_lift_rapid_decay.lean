-- Prove2me | solution 1 for GlobalTheory.T.newform_lift_rapid_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:50.004971+00:00
-- url     : https://prove2.me/submissions/c5a468b0-e326-4910-836f-96b30fcd8866

import Mathlib
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_fe.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecayStatement
import Theorems.hex_74.hex_89.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_main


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.F5 := by
  first | exact @GlobalTheory.CompanionTheory.NewformLiftDecay.main | exact GlobalTheory.CompanionTheory.NewformLiftDecay.main | (intros; apply GlobalTheory.CompanionTheory.NewformLiftDecay.main <;> assumption)
end _root_.GlobalTheory.T
