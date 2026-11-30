-- Prove2me | solution 1 for Formalism.MainNotions.not_mem_avRec_of_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:02:13.446619+00:00
-- url     : https://prove2.me/submissions/95c42519-fb1a-4945-aec2-a9ca49859f99

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Theorems.hex_47.hex_a9.Thm_Formalism_MainNotions_mem_avRec
import Theorems.hex_50.hex_0a.Thm_Formalism_MainNotions_prime_of_mem_avPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution {D : D7} {v : PlE D.host} {p : ℕ} (hp : p.Prime) (hpav : p ∉ avPrimes D)
    (hv : v ∈ placesOver D.host.E p) : v ∉ AvRec D := by
  intro hv'
  obtain ⟨q, hq, hvq⟩ := (mem_avRec v).mp hv'
  by_cases hqp : q = p
  · exact hpav (hqp ▸ hq)
  have hcop : Nat.Coprime q p := (Nat.coprime_primes (prime_of_mem_avPrimes hq) hp).mpr hqp
  have h1 : ((Nat.gcd q p : ℤ) : 𝓞 D.host.E) =
      (q : 𝓞 D.host.E) * (Nat.gcdA q p : 𝓞 D.host.E) + (p : 𝓞 D.host.E) * (Nat.gcdB q p : 𝓞 D.host.E) := by
    rw [Nat.gcd_eq_gcd_ab]
    push_cast
    ring
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one, Int.cast_one] at h1
  have hq' : ((q : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal := hvq
  have hp' : ((p : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal := hv
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, h1]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq') (Ideal.mul_mem_right _ _ hp')
end Formalism.MainNotions
