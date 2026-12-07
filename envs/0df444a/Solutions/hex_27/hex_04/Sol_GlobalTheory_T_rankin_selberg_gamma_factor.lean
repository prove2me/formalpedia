-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_gamma_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:16:38.974554+00:00
-- url     : https://prove2.me/submissions/c9b0ed1a-639c-4c72-a35d-ae5a385a1882

import Mathlib
import Definitions.hex_48.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaFactor
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2e.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaFactorStatement
import Theorems.hex_c1.hex_d3.Thm_GlobalTheory_CompanionTheory_TateGamma_gam_strip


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
theorem _root_.solution : Ad3.R.LocalGammaFunctionalEquation := by
  first | exact @GlobalTheory.CompanionTheory.TateGamma.gam_strip | exact GlobalTheory.CompanionTheory.TateGamma.gam_strip | (intros; apply GlobalTheory.CompanionTheory.TateGamma.gam_strip <;> assumption)
end _root_.GlobalTheory.T
