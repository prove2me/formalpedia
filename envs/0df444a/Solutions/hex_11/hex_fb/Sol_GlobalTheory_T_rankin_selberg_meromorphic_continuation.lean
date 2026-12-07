-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_meromorphic_continuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:05.159457+00:00
-- url     : https://prove2.me/submissions/33058c35-e6c2-4d12-9808-c67947c7de33

import Mathlib
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_bf.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuationStatement
import Theorems.hex_1f.hex_b2.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_a10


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
theorem _root_.solution : Ad3.Loc2 → Ad3.R.A10 := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.a10 | exact GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.a10 | (intros; apply GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.a10 <;> assumption)
end _root_.GlobalTheory.T
