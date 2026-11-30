-- Prove2me | solution 1 for GlobalTheory.T.prime_natCast_completed_laurent_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:44.884975+00:00
-- url     : https://prove2.me/submissions/55c478e2-2cbc-4be9-a41c-6bba7d449389

import Mathlib
import Definitions.hex_81.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrime
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_fa.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrimeStatement
import Theorems.hex_85.hex_96.Thm_GlobalTheory_K5_prime_natCast_completedLaurentRing_of_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], Prime (p : O0 p) := by
  first | exact @GlobalTheory.K5.prime_natCast_completedLaurentRing_of_prime | exact GlobalTheory.K5.prime_natCast_completedLaurentRing_of_prime | (intros; apply GlobalTheory.K5.prime_natCast_completedLaurentRing_of_prime <;> assumption)
end _root_.GlobalTheory.T
