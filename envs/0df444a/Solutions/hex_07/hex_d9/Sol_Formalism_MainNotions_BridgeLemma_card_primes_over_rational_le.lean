-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.card_primes_over_rational_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:15:01.507084+00:00
-- url     : https://prove2.me/submissions/a6daabe8-fbfd-41dd-98fe-976637e349f2

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain Ideal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ)
    (hn : n.Prime) [DecidableEq (HeightOneSpectrum (𝓞 F))] :
    (S.filter (fun p => absNorm (under ℤ p.asIdeal) = n)).card ≤ Module.finrank ℚ F := by
  classical
  have : Fact n.Prime := ⟨hn⟩
  have hp0 : (span {(n : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    exact_mod_cast hn.ne_zero
  refine le_trans (Finset.card_le_card_of_injOn (t := IsDedekindDomain.primesOverFinset (span {(n : ℤ)}) (𝓞 F))
    (fun p => p.asIdeal) ?_ ?_) (Ideal.card_primesOverFinset_le_finrank (𝓞 F) ℚ F hp0)
  · intro p hp
    have hp' : absNorm (under ℤ p.asIdeal) = n := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    refine ⟨p.isPrime, ?_⟩
    have := Int.liesOver_span_absNorm p.asIdeal
    rwa [hp'] at this
  · intro p _ p' _ h
    exact HeightOneSpectrum.ext h
end Formalism.MainNotions.BridgeLemma
