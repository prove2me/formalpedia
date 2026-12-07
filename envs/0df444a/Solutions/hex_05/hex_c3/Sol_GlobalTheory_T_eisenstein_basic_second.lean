-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_basic_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:42.313994+00:00
-- url     : https://prove2.me/submissions/f5777919-0a32-4e34-856c-489ea641c4b0

import Mathlib
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecond
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_cc.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecondStatement
import Theorems.hex_1b.hex_43.Thm_GlobalTheory_CompanionTheory_RankinEuler_e2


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.E2 := by
  first | exact @GlobalTheory.CompanionTheory.RankinEuler.e2 | exact GlobalTheory.CompanionTheory.RankinEuler.e2 | (intros; apply GlobalTheory.CompanionTheory.RankinEuler.e2 <;> assumption)
end _root_.GlobalTheory.T
