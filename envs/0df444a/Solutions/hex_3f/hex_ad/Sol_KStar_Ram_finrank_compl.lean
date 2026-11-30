-- Prove2me | solution 1 for KStar.Ram.finrank_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:27:19.966132+00:00
-- url     : https://prove2.me/submissions/46fa803d-cbf0-4b11-bff2-ff78f23cb96b

import Definitions.hex_4c.hex_84.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplDefY
import Definitions.hex_c1.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LocDiffY
import Definitions.hex_c1.hex_70.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDisc
import Definitions.hex_95.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_EmbDefY
import Definitions.hex_1a.hex_95.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_SplitDef
import Definitions.hex_1c.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplY
import Theorems.hex_a3.hex_27.Thm_KStar_Ram_finrank_complIntegers
import Theorems.hex_39.hex_78.Thm_KStar_Ram_existsUnique_padic_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open NumberField IsDedekindDomain IsLocalRing
variable {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
  (l : ℕ) [Fact l.Prime] [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})]
private theorem ramificationIdx_mul_inertiaDeg_eq_one_of_splitsIn (hs : SplitsIn l E) :
    w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ = 1 := by
  classical
  have hl : (l : ℕ).Prime := Fact.out
  haveI hp : (Ideal.span {(l : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hl.ne_zero)).2 (Nat.prime_iff_prime_int.1 hl)
  haveI : Fintype ((Ideal.span {(l : ℤ)}).primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(l : ℤ)}) (𝓞 E)
  rw [NumberField.RingOfIntegers.rank] at hsum
  have hcard : Fintype.card ((Ideal.span {(l : ℤ)}).primesOver (𝓞 E)) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hs
  have hge : ∀ q : (Ideal.span {(l : ℤ)}).primesOver (𝓞 E),
      1 ≤ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    intro q
    haveI : q.1.IsPrime := q.2.1
    exact Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (Ideal.ramificationIdx_pos q.1 ℤ).ne' (Ideal.inertiaDeg_pos q.1 ℤ).ne')
  let q0 : (Ideal.span {(l : ℤ)}).primesOver (𝓞 E) := ⟨w.asIdeal, w.isPrime, inferInstance⟩
  by_contra hne
  have hlt : ∑ _q : (Ideal.span {(l : ℤ)}).primesOver (𝓞 E), (1 : ℕ) <
      ∑ q : (Ideal.span {(l : ℤ)}).primesOver (𝓞 E), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
    Finset.sum_lt_sum (fun q _ => hge q) ⟨q0, Finset.mem_univ _, lt_of_le_of_ne (hge q0) (Ne.symm hne)⟩
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hlt
  exact lt_irrefl _ hlt
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open NumberField IsDedekindDomain IsLocalRing
variable {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
  (l : ℕ) [Fact l.Prime] [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})]
namespace KStar.Ram
theorem _root_.solution [Algebra ℚ_[l] (w.adicCompletion E)]
    [ContinuousSMul ℚ_[l] (w.adicCompletion E)] :
    Module.Finite ℚ_[l] (w.adicCompletion E) ∧
      Module.finrank ℚ_[l] (w.adicCompletion E) =
        w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ ∧
      (SplitsIn l E → Function.Bijective (algebraMap ℚ_[l] (w.adicCompletion E))) := by
  obtain ⟨f, F, -, -, hFf, -, huF⟩ := existsUnique_padic_hom w l
  have hF : algebraMap ℚ_[l] (w.adicCompletion E) = F :=
    huF _ (continuous_algebraMap ℚ_[l] (w.adicCompletion E))
  letI : Algebra ℤ_[l] (w.adicCompletionIntegers E) := f.toAlgebra
  letI : Algebra ℤ_[l] (w.adicCompletion E) :=
    ((algebraMap ℚ_[l] (w.adicCompletion E)).comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra
  haveI : IsScalarTower ℤ_[l] ℚ_[l] (w.adicCompletion E) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower ℤ_[l] (w.adicCompletionIntegers E) (w.adicCompletion E) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show algebraMap ℚ_[l] (w.adicCompletion E) (x : ℚ_[l]) =
        ((f x : w.adicCompletionIntegers E) : w.adicCompletion E)
      rw [hF, hFf]
  obtain ⟨-, -, -, hrank⟩ := finrank_complIntegers w l
  have hK : Module.finrank ℚ_[l] (w.adicCompletion E) =
      Module.finrank ℤ_[l] (w.adicCompletionIntegers E) :=
    IsFractionRing.finrank_eq ℤ_[l] ℚ_[l] (w.adicCompletionIntegers E) (w.adicCompletion E)
  have hpos : 0 < Module.finrank ℚ_[l] (w.adicCompletion E) := by
    rw [hK, hrank]
    exact Nat.mul_pos (Ideal.ramificationIdx_pos w.asIdeal ℤ) (Ideal.inertiaDeg_pos w.asIdeal ℤ)
  haveI : Module.Finite ℚ_[l] (w.adicCompletion E) := Module.finite_of_finrank_pos hpos
  refine ⟨inferInstance, hK.trans hrank, fun hs => ?_⟩
  have h1 : Module.finrank ℚ_[l] (w.adicCompletion E) = 1 := by
    rw [hK, hrank, ramificationIdx_mul_inertiaDeg_eq_one_of_splitsIn w l hs]
  refine ⟨(algebraMap ℚ_[l] (w.adicCompletion E)).injective, fun x => ?_⟩
  have htop := Subalgebra.bot_eq_top_of_finrank_eq_one h1
  have hx : x ∈ (⊥ : Subalgebra ℚ_[l] (w.adicCompletion E)) := by
    rw [htop]
    trivial
  obtain ⟨q, hq⟩ := Algebra.mem_bot.1 hx
  exact ⟨q, hq⟩
end KStar.Ram
