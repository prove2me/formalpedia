-- Prove2me | solution 1 for GlobalTheory.T.newform_lift_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:54.563576+00:00
-- url     : https://prove2.me/submissions/e74307a1-d089-44f9-8f62-83768682ce8e

import Mathlib
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_01.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductorStatement
import Theorems.hex_91.hex_de.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_f0b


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.F0b := by
  first | exact @GlobalTheory.CompanionTheory.NewformLiftConductor.f0b | exact GlobalTheory.CompanionTheory.NewformLiftConductor.f0b | (intros; apply GlobalTheory.CompanionTheory.NewformLiftConductor.f0b <;> assumption)
end _root_.GlobalTheory.T
