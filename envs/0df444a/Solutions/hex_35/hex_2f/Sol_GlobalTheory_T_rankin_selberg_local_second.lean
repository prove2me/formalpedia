-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_local_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:59.764115+00:00
-- url     : https://prove2.me/submissions/32ef692c-eb52-450b-be17-79340dad11f3

import Mathlib
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecond
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f0.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecondStatement
import Theorems.hex_12.hex_3e.Thm_GlobalTheory_CompanionTheory_RSLocal_a2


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
theorem _root_.solution : Ad3.R.A2 := by
  first | exact @GlobalTheory.CompanionTheory.RSLocal.a2 | exact GlobalTheory.CompanionTheory.RSLocal.a2 | (intros; apply GlobalTheory.CompanionTheory.RSLocal.a2 <;> assumption)
end _root_.GlobalTheory.T
