-- Prove2me | solution 1 for GlobalTheory.QuadPlaces.eq_of_absNorm_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:12.712136+00:00
-- url     : https://prove2.me/submissions/97f12d00-dd9c-4be3-9e44-d1726b2fdd9a

import Mathlib
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_51.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfAbsNormEqSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.QuadPlaces
namespace GlobalTheory.QuadPlaces
theorem _root_.solution {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsGalois K M] (h2 : Module.finrank K M = 2) (w w' : HeightOneSpectrum (𝓞 M))
    (hN : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ 2)
    (hw' : w'.under (𝓞 K) = w.under (𝓞 K)) : w' = w := by
  set v := w.under (𝓞 K) with hv
  have : v.asIdeal.IsPrime := v.isPrime
  have : w.asIdeal.IsPrime := w.isPrime
  have hl : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hl' : w'.asIdeal.LiesOver v.asIdeal := ⟨by rw [← hw']; rfl⟩
  have hpow := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  have hf : w.asIdeal.inertiaDeg (𝓞 K) = 2 :=
    Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm v) (hpow.trans hN)
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 M) (M ≃ₐ[K] M)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (M ≃ₐ[K] M), hf, IsGalois.card_aut_eq_finrank, h2,
    ← mul_assoc] at hfund
  have h1 : (v.asIdeal.primesOver (𝓞 M)).ncard * v.asIdeal.ramificationIdxIn (𝓞 M) = 1 := by omega
  obtain ⟨P, hP⟩ := Set.ncard_eq_one.1 (Nat.eq_one_of_mul_eq_one_right h1)
  have a : w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M) := ⟨w.isPrime, hl⟩
  have b : w'.asIdeal ∈ v.asIdeal.primesOver (𝓞 M) := ⟨w'.isPrime, hl'⟩
  rw [hP, Set.mem_singleton_iff] at a b
  exact HeightOneSpectrum.ext (b.trans a.symm)
end GlobalTheory.QuadPlaces
