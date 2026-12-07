-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_euler_product_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:49:15.954838+00:00
-- url     : https://prove2.me/submissions/3e82ec55-659c-4a31-ac33-72c6d31183c2

import Mathlib
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_50.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartialStatement
import Theorems.hex_61.hex_5d.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_e6a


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
theorem _root_.solution : Ad3.Loc2 → Ad3.R.B0 → Ad3.R.A10 → Ad3.R.M0 → Ad3.R.E4 → Ad3.R.E0 → Ad3.R.E1 → Ad3.R.E2 → Ad3.R.UnramifiedEulerProductIntegral := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.e6a | exact GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.e6a | (intros; apply GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.e6a <;> assumption)
end _root_.GlobalTheory.T
