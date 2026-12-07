-- Prove2me | solution 1 for GlobalTheory.T.newform_lift_whittaker_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:06.946957+00:00
-- url     : https://prove2.me/submissions/281891b5-969b-4dcf-ae1a-558225bfd63d

import Mathlib
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_7c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansionStatement
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_CompanionTheory_RsWhittaker_whittaker_of_lift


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
theorem _root_.solution : Ad3.R.F2 := by
  first | exact @GlobalTheory.CompanionTheory.RsWhittaker.whittaker_of_lift | exact GlobalTheory.CompanionTheory.RsWhittaker.whittaker_of_lift | (intros; apply GlobalTheory.CompanionTheory.RsWhittaker.whittaker_of_lift <;> assumption)
end _root_.GlobalTheory.T
