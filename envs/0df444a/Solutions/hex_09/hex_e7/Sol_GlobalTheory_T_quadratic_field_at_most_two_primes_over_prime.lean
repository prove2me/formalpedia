-- Prove2me | solution 1 for GlobalTheory.T.quadratic_field_at_most_two_primes_over_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:15.379293+00:00
-- url     : https://prove2.me/submissions/22cdbff9-bd18-4c84-ac08-b888f8a847ab

import Mathlib
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticAtMostTwoPrimesOver
import Mathlib
import Definitions.hex_06.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticAtMostTwoPrimesOverStatement
import Theorems.hex_51.hex_ad.Thm_GlobalTheory_quadratic_at_most_two_primes_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (q : ℕ), q.Prime → ∀ P₁ P₂ P₃ : HeightOneSpectrum (𝓞 K), ((q : ℕ) : 𝓞 K) ∈ P₁.asIdeal → ((q : ℕ) : 𝓞 K) ∈ P₂.asIdeal → ((q : ℕ) : 𝓞 K) ∈ P₃.asIdeal → P₁ = P₂ ∨ P₁ = P₃ ∨ P₂ = P₃ := by
  first | exact @GlobalTheory.quadratic_at_most_two_primes_over | exact GlobalTheory.quadratic_at_most_two_primes_over | (intros; apply GlobalTheory.quadratic_at_most_two_primes_over <;> assumption)
end _root_.GlobalTheory.T
