-- Prove2me | solution 1 for GlobalTheory.T.newform_torus_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:43.654289+00:00
-- url     : https://prove2.me/submissions/d92be057-ef79-4256-a2bb-8dcfffd021bb

import Mathlib
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishingStatement
import Theorems.hex_12.hex_f5.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_spherical_whittaker_eq_zero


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
theorem _root_.solution : Ad3.R.C1 → Ad3.R.U0 := by
  first | exact @GlobalTheory.CompanionTheory.RankinTorusVanishing.spherical_whittaker_eq_zero | exact GlobalTheory.CompanionTheory.RankinTorusVanishing.spherical_whittaker_eq_zero | (intros; apply GlobalTheory.CompanionTheory.RankinTorusVanishing.spherical_whittaker_eq_zero <;> assumption)
end _root_.GlobalTheory.T
