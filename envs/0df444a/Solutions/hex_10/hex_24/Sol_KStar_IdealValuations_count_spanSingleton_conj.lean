-- Prove2me | solution 1 for KStar.IdealValuations.count_spanSingleton_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:36:18.832631+00:00
-- url     : https://prove2.me/submissions/09b41bbe-3add-4cba-822d-02c37cedd5a2

import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ResidueUnit
import Mathlib
import Definitions.hex_bf.hex_9c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ConjCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
private theorem count_coe_map_conj (v : HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 K)) :
    FractionalIdeal.count K v
        ((J.map (ringOfIntegersComplexConj K).toRingEquiv : Ideal (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.count K (conjPrime v) (J : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  set c := (ringOfIntegersComplexConj K).toRingEquiv with hc
  rcases eq_or_ne J 0 with rfl | hJ
  · simp [FractionalIdeal.count_zero]
  have hJ' : J.map c ≠ 0 := by
    intro h
    exact hJ ((Ideal.map_eq_bot_iff_of_injective c.injective).mp h)
  rw [FractionalIdeal.count_coe K v hJ', FractionalIdeal.count_coe K _ hJ]
  congr 1
  refine eq_of_forall_le_iff fun n => ?_
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ') v.associates_irreducible,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ)
      (conjPrime v).associates_irreducible,
    ← Associates.mk_pow, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd,
    Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  have h1 : (conjPrime v).asIdeal = v.asIdeal.comap c := rfl
  rw [h1, ← Ideal.map_symm, ← Ideal.map_symm, Ideal.map_pow]
private theorem count_spanSingleton_conj_int (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (complexConj K (a : K))) =
      FractionalIdeal.count K (conjPrime v) (FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)) := by
  have h := count_coe_map_conj v (Ideal.span {a})
  rw [Ideal.map_span, Set.image_singleton, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.coeIdeal_span_singleton] at h
  exact h
end KStar.IdealValuations
end

set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
namespace KStar.IdealValuations
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (complexConj K x)) =
      FractionalIdeal.count K (conjPrime v) (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [FractionalIdeal.count_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have ha0 : algebraMap (𝓞 K) K a ≠ 0 := fun h => hx (by simp [h])
  have hb0 : algebraMap (𝓞 K) K b ≠ 0 := fun h => hx (by simp [h])
  have key : ∀ (w : HeightOneSpectrum (𝓞 K)) (y z : K), y ≠ 0 → z ≠ 0 →
      FractionalIdeal.count K w (FractionalIdeal.spanSingleton (𝓞 K)⁰ (y / z)) =
        FractionalIdeal.count K w (FractionalIdeal.spanSingleton (𝓞 K)⁰ y) -
        FractionalIdeal.count K w (FractionalIdeal.spanSingleton (𝓞 K)⁰ z) := by
    intro w y z hy hz
    rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul K w (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hz)),
      ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv, sub_eq_add_neg]
  rw [map_div₀, key _ _ _ (by simpa using ha0) (by simpa using hb0), key _ _ _ ha0 hb0]
  congr 1
  · exact count_spanSingleton_conj_int v a
  · exact count_spanSingleton_conj_int v b
end KStar.IdealValuations
