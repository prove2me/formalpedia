-- Prove2me | solution 1 for GlobalTheory.CharVal.intAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:59:54.598161+00:00
-- url     : https://prove2.me/submissions/628766aa-ae4e-458e-8c90-1c701b32f38f

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain in
open scoped Pointwise in
variable {E : Type} [Field E] [NumberField E] in
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)} in
private lemma valuation_algebraMap_eq_one_of_notMem' {s : 𝓞 E} (hs : s ∉ P.asIdeal) :
    P.valuation E (algebraMap (𝓞 E) E s) = 1 :=
  le_antisymm (P.valuation_le_one s) (not_lt.1 fun h => hs ((P.valuation_lt_one_iff_mem s).1 h))
end GlobalTheory.CharVal
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
namespace GlobalTheory.CharVal
namespace _root_.GlobalTheory.CharVal
theorem _root_.solution (x : E) :
    _root_.Formalism.L2.Col.IntAt P x ↔ P.valuation E x ≤ 1 := by
  constructor
  · rintro ⟨r, s, hs, hsr⟩
    have h := congrArg (P.valuation E) hsr
    rw [map_mul, valuation_algebraMap_eq_one_of_notMem' hs, one_mul] at h
    rw [h]
    exact P.valuation_le_one r
  · intro hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb' : algebraMap (𝓞 E) E b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    set k := (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {b})).factors with hk
    have hbv := P.intValuation_if_neg hb0
    rw [← hk] at hbv
    have hbk : b ∈ P.asIdeal ^ k := (P.intValuation_le_pow_iff_mem b k).1 hbv.le
    have hbk1 : b ∉ P.asIdeal ^ (k + 1) := by
      rw [← P.intValuation_le_pow_iff_mem, hbv, WithZero.exp_le_exp]
      push_cast
      omega
    have hak : a ∈ P.asIdeal ^ k := by
      rw [← P.intValuation_le_pow_iff_mem, ← hbv, ← P.valuation_of_algebraMap (K := E),
        ← P.valuation_of_algebraMap (K := E)]
      rw [map_div₀] at hx
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb'))).1 hx
    obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hbk)
    have hQP : ¬ Q ≤ P.asIdeal := by
      intro hle
      apply hbk1
      rw [pow_succ, ← Ideal.span_singleton_le_iff_mem, hQ]
      exact Ideal.mul_mono_right hle
    obtain ⟨s, hsQ, hsP⟩ := Set.not_subset.1 hQP
    have hsa : a * s ∈ Ideal.span {b} := by
      rw [hQ]
      exact Ideal.mul_mem_mul hak hsQ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hsa
    refine ⟨c, s, hsP, ?_⟩
    rw [mul_div_assoc', div_eq_iff hb', ← map_mul, ← map_mul, hc, mul_comm s a]
end _root_.GlobalTheory.CharVal
end GlobalTheory.CharVal
