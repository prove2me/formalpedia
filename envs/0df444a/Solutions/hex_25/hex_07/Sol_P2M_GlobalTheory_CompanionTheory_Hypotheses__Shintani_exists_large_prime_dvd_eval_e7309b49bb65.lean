-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_large_prime_dvd_eval_e7309b49bb65
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:23.66455+00:00
-- url     : https://prove2.me/submissions/e60a6e85-0902-40db-af9c-63cc7d8fc0b2

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_82.hex_7f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_LargePrimeDivisors
import Definitions.hex_c1.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoiding
import Theorems.hex_1a.hex_4a.Thm_P2M_UpperTheory_Reformulated_B_P6_LargePrimeDivisors_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_large_prime_dvd_eval_8fd8b0229643


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution (f : ℤ[X]) (hf : 0 < f.natDegree) (N : ℕ) :
    ∃ (p : ℕ) (m : ℤ), p.Prime ∧ N < p ∧ (p : ℤ) ∣ f.eval m :=
  _root_.UpperTheory.Reformulated.B.P6.LargePrimeDivisors.GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.exists_large_prime_dvd_eval f hf N
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
