-- Prove2me | solution 1 for GlobalTheory.T.finite_frameCoeffRing_quotient_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:03.875878+00:00
-- url     : https://prove2.me/submissions/0ab6b7b7-bca6-44db-acab-5d40842b6108

import Mathlib
import Definitions.hex_98.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFrameCoeffRingQuotientPrime
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFrameCoeffRingQuotientPrimeStatement
import Theorems.hex_5b.hex_43.Thm_GlobalTheory_FrameQuot_finite_quot_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) (N : ℕ) (F : Frame l ι N), F.Ok → Finite (F.O ⧸ Ideal.span {((l : ℕ) : F.O)}) := by
  first | exact @GlobalTheory.FrameQuot.finite_quot_prime | exact GlobalTheory.FrameQuot.finite_quot_prime | (intros; apply GlobalTheory.FrameQuot.finite_quot_prime <;> assumption)
end _root_.GlobalTheory.T
