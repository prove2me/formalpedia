-- Prove2me | solution 1 for GlobalTheory.TrueChars.exists_nat_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:29:04.628916+00:00
-- url     : https://prove2.me/submissions/ed5e370f-4c92-43ae-a47f-d5391c6f1cfd

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6f.hex_73.Thm_GlobalTheory_exists_nat_congr_of_absNorm_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
namespace GlobalTheory.TrueChars
theorem _root_.solution {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] (j : K →+* E) {p : ℕ}
    (hp : p.Prime) {b : 𝓞 K} (hb : Ideal.absNorm (Ideal.span {b}) = p) (x : K) :
    ∃ n d : ℕ, (∀ w : HeightOneSpectrum (𝓞 E), RingOfIntegers.mapRingHom j b ∈ w.asIdeal →
        (d : 𝓞 E ⧸ w.asIdeal) ≠ 0) ∧
      ((∀ w : HeightOneSpectrum (𝓞 E), RingOfIntegers.mapRingHom j b ∈ w.asIdeal → IntAt w (j x) →
        (d : 𝓞 E ⧸ w.asIdeal) * redP w (j x) = n) ∨
      (∀ w : HeightOneSpectrum (𝓞 E), RingOfIntegers.mapRingHom j b ∈ w.asIdeal → IntAt w (j x) →
        (n : 𝓞 E ⧸ w.asIdeal) * redP w (j x) = d)) := by
  have hprime : (Ideal.span {b}).IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hb]; exact hp)
  have hb0 : Ideal.span {b} ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hb
    exact hp.ne_zero hb.symm
  let P : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {b}, hprime, hb0⟩
  set J := RingOfIntegers.mapRingHom j with hJ
  have hle : ∀ w : HeightOneSpectrum (𝓞 E), J b ∈ w.asIdeal → P.asIdeal = w.asIdeal.comap J := fun w hw =>
    P.isMaximal.eq_of_le (Ideal.comap_ne_top J w.isPrime.ne_top) ((Ideal.span_singleton_le_iff_mem _).2 hw)
  have hcong : ∀ (y : 𝓞 K) (a : ℕ), y - (a : 𝓞 K) ∈ P.asIdeal → ∀ w : HeightOneSpectrum (𝓞 E), J b ∈ w.asIdeal →
      Ideal.Quotient.mk w.asIdeal (J y) = a := fun y a h w hw => by
    rw [hle w hw, Ideal.mem_comap, map_sub, map_natCast, ← Ideal.Quotient.eq, map_natCast] at h
    exact h
  have hmul : ∀ (r s : 𝓞 K), x * algebraMap (𝓞 K) K s = algebraMap (𝓞 K) K r → ∀ w : HeightOneSpectrum (𝓞 E),
      IntAt w (j x) → Ideal.Quotient.mk w.asIdeal (J s) * redP w (j x) = Ideal.Quotient.mk w.asIdeal (J r) :=
    fun r s h w hw => by
    rw [← reduction_coe, ← reduction_coe, ← reduction_mul (IntAt.coe _ _) hw]
    congr 1
    have := congrArg j h
    rw [map_mul, mul_comm] at this
    exact this
  obtain ⟨n, ⟨d, hd⟩, h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq (K := K) x
  obtain ⟨n', hn'⟩ := exists_nat_congr_of_absNorm_prime P.asIdeal hprime.ne_top hp hb n
  obtain ⟨d', hd'⟩ := exists_nat_congr_of_absNorm_prime P.asIdeal hprime.ne_top hp hb d
  refine ⟨n', d', fun w hw => ?_, ?_⟩
  · rw [← hcong d d' hd' w hw]
    intro h0
    apply hd
    show d ∈ P.asIdeal
    rw [hle w hw, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  · rcases h with h | h
    · left
      intro w hw hi
      rw [← hcong d d' hd' w hw, ← hcong n n' hn' w hw]
      exact hmul n d h w hi
    · right
      intro w hw hi
      rw [← hcong d d' hd' w hw, ← hcong n n' hn' w hw]
      exact hmul d n h w hi
end GlobalTheory.TrueChars
