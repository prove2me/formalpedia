-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_sixth_of_earlier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:26.461326+00:00
-- url     : https://prove2.me/submissions/cbfbd8c2-d4ce-4d57-a8b6-f9be03d65aa0

import Mathlib
import Definitions.hex_4a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSixthOfEarlier
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f4.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSixthOfEarlierStatement
import Theorems.hex_2a.hex_be.Thm_GlobalTheory_CompanionTheory_RankinSelberg_Trilinear_zv_eq_trilinear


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
theorem _root_.solution : Ad3.R.A1 → Ad3.R.A3 → Ad3.R.A4 → Ad3.R.A5 → Ad3.R.A6 := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelberg.Trilinear.zv_eq_trilinear | exact GlobalTheory.CompanionTheory.RankinSelberg.Trilinear.zv_eq_trilinear | (intros; apply GlobalTheory.CompanionTheory.RankinSelberg.Trilinear.zv_eq_trilinear <;> assumption)
end _root_.GlobalTheory.T
