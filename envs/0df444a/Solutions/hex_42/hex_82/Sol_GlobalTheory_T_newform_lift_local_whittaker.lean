-- Prove2me | solution 1 for GlobalTheory.T.newform_lift_local_whittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:43:20.657462+00:00
-- url     : https://prove2.me/submissions/f165e6ce-d7ce-4cff-9f71-e09170af3164

import Mathlib
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_56.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittakerStatement
import Theorems.hex_ee.hex_ce.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_f7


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
theorem _root_.solution : Ad3.Loc2 → Ad3.R.B0 → Ad3.R.U0 → Ad3.R.U1 → Ad3.R.M0 → Ad3.R.M1 → Ad3.R.F0b → Ad3.R.F1 → Ad3.R.F2 → Ad3.R.F3 → Ad3.R.F4 → Ad3.R.F7 := by
  first | exact @GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.f7 | exact GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.f7 | (intros; apply GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.f7 <;> assumption)
end _root_.GlobalTheory.T
