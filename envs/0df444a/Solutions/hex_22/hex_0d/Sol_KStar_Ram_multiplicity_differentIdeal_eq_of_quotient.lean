-- Prove2me | solution 1 for KStar.Ram.multiplicity_differentIdeal_eq_of_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:14.951918+00:00
-- url     : https://prove2.me/submissions/c8a6b8f3-30f1-4486-b417-0849430e1ccb

import Mathlib
import Definitions.hex_c1.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LocDiffY
import Theorems.hex_86.hex_3d.Thm_KStar_Ram_pow_dvd_differentIdeal_iff_trace_quotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
section Helpers
open nonZeroDivisors Module
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
end Helpers
section
variable {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [CharZero A]
omit [IsPrincipalIdealRing A] [Module.Finite A B] [CharZero A] in
private theorem locDiffY_span_ne {p : A} (hp : p ≠ 0) :
    (Ideal.span {p}).map (algebraMap A B) ≠ ⊥ := by
  rw [ne_eq, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)]
  simpa using hp
omit [IsPrincipalIdealRing A] [Module.Finite A B] [CharZero A] in
private theorem locDiffY_P_ne {p : A} (hp : p ≠ 0) (P : Ideal B) [P.LiesOver (Ideal.span {p})] :
    P ≠ ⊥ :=
  ne_bot_of_le_ne_bot (locDiffY_span_ne hp)
    (Ideal.map_le_of_le_comap (P.over_def (Ideal.span {p})).le)
omit [IsPrincipalIdealRing A] [Module.Finite A B] [CharZero A] in
private theorem locDiffY_decomp {p : A} (hp : p ≠ 0) (P : Ideal B) [P.IsPrime]
    [P.LiesOver (Ideal.span {p})] (n : ℕ) :
    ∃ Q : Ideal B, IsCoprime P Q ∧
      P ^ (n * P.ramificationIdx A) * Q = Ideal.span {algebraMap A B (p ^ n)} := by
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (locDiffY_P_ne hp P)
  obtain ⟨Q, h₁, h₂⟩ := Ideal.eq_prime_pow_mul_coprime (locDiffY_span_ne (B := B) hp) P
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ _
    (locDiffY_span_ne hp)] at h₂
  refine ⟨Q ^ n, (Ideal.isCoprime_iff_sup_eq.mpr h₁).pow_right, ?_⟩
  rw [mul_comm n, pow_mul, ← mul_pow, ← h₂, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow, map_pow]
end
private theorem locDiffY_bij {B B' : Type*} [CommRing B] [CommRing B'] (g : B →+* B')
    {I : Ideal B} {J : Ideal B'} (h : J.comap g = I) (hs : ∀ y, ∃ x, y - g x ∈ J) :
    Function.Bijective (Ideal.quotientMap J g h.ge) := by
  refine ⟨Ideal.quotientMap_injective' h.le, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := hs y
  exact ⟨Ideal.Quotient.mk _ x, by rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq]; exact hx⟩
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
namespace KStar.Ram
theorem _root_.solution {A B A' B' : Type*}
    [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [CharZero A]
    [CommRing A'] [IsDomain A'] [IsPrincipalIdealRing A'] [CommRing B'] [IsDedekindDomain B']
    [Algebra A' B'] [Module.IsTorsionFree A' B'] [Module.Finite A' B'] [CharZero A']
    (f : A →+* A') (g : B →+* B') (hfg : g.comp (algebraMap A B) = (algebraMap A' B').comp f)
    {p : A} (hp : Prime p) (hp' : Prime (f p)) (P : Ideal B) (P' : Ideal B') [P.IsPrime]
    [P'.IsPrime] [P.LiesOver (Ideal.span {p})] [P'.LiesOver (Ideal.span {f p})]
    (hf : ∀ (n : ℕ) (y : A'), ∃ x : A, f p ^ n ∣ y - f x)
    (hf' : ∀ (n : ℕ) (x : A), f p ^ n ∣ f x → p ^ n ∣ x)
    (hg : ∀ (n : ℕ) (y : B'), ∃ x : B, y - g x ∈ P' ^ n)
    (hg' : ∀ n : ℕ, (P' ^ n).comap g = P ^ n) :
    P.ramificationIdx A = P'.ramificationIdx A' ∧ P.inertiaDeg A = P'.inertiaDeg A' ∧
      multiplicity P (differentIdeal A B) = multiplicity P' (differentIdeal A' B') := by
  have hfg' : ∀ a, g (algebraMap A B a) = algebraMap A' B' (f a) := fun a => congr($hfg a)
  have hP0 := locDiffY_P_ne hp.ne_zero P
  have hP0' := locDiffY_P_ne hp'.ne_zero P'
  have he : P.ramificationIdx A = P'.ramificationIdx A' := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {p}) P
      (locDiffY_span_ne hp.ne_zero),
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {f p}) P'
      (locDiffY_span_ne hp'.ne_zero)]
    refine multiplicity_eq_of_emultiplicity_eq (emultiplicity_eq_emultiplicity_iff.mpr fun m => ?_)
    simp only [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]
    rw [← hg', Ideal.mem_comap, hfg']
  have hfc : ∀ n : ℕ, (Ideal.span {f p ^ n}).comap f = Ideal.span {p ^ n} := by
    intro n
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact ⟨hf' n x, fun h => by simpa using map_dvd f h⟩
  refine ⟨he, ?_, ?_⟩
  · have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
    have : P'.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0'
    have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
    have : (Ideal.span {f p}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp'.irreducible
    rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {p}) P,
      Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {f p}) P']
    have h1 : (Ideal.span {f p}).comap f = Ideal.span {p} := by simpa using hfc 1
    have h2 : P'.comap g = P := by simpa using hg' 1
    refine Algebra.finrank_eq_of_equiv_equiv
      (RingEquiv.ofBijective _ (locDiffY_bij f h1 fun y => by
        simpa [Ideal.mem_span_singleton] using hf 1 y))
      (RingEquiv.ofBijective _ (locDiffY_bij g h2 fun y => by simpa using hg 1 y)) ?_
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
    exact congrArg (Ideal.Quotient.mk P') (hfg' a).symm
  · refine multiplicity_eq_of_emultiplicity_eq (emultiplicity_eq_emultiplicity_iff.mpr fun k => ?_)
    obtain ⟨Q, -, hQ⟩ := locDiffY_decomp hp.ne_zero P k
    obtain ⟨Q', -, hQ'⟩ := locDiffY_decomp hp'.ne_zero P' k
    have he0 : 0 < P.ramificationIdx A := Ideal.ramificationIdx_pos _ _
    have hk : k ≤ k * P.ramificationIdx A := Nat.le_mul_of_pos_right _ he0
    let : Algebra (A ⧸ Ideal.span {p ^ k}) (B ⧸ P ^ (k * P.ramificationIdx A)) :=
      Ideal.Quotient.algebraQuotientOfLEComap (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, ← hQ]
        exact Ideal.mul_le_left)
    have : IsScalarTower A (A ⧸ Ideal.span {p ^ k}) (B ⧸ P ^ (k * P.ramificationIdx A)) :=
      .of_algebraMap_eq' rfl
    let : Algebra (A' ⧸ Ideal.span {f p ^ k}) (B' ⧸ P' ^ (k * P'.ramificationIdx A')) :=
      Ideal.Quotient.algebraQuotientOfLEComap (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, ← hQ']
        exact Ideal.mul_le_left)
    have : IsScalarTower A' (A' ⧸ Ideal.span {f p ^ k})
        (B' ⧸ P' ^ (k * P'.ramificationIdx A')) := .of_algebraMap_eq' rfl
    rw [pow_dvd_differentIdeal_iff_trace_quotient hp P hk,
      pow_dvd_differentIdeal_iff_trace_quotient hp' P' (n := k) (he ▸ hk)]
    have h2 : (P' ^ (k * P'.ramificationIdx A')).comap g = P ^ (k * P.ramificationIdx A) := by
      rw [hg', he]
    have key : ∀ x : B, Algebra.trace (A ⧸ Ideal.span {p ^ k})
        (B ⧸ P ^ (k * P.ramificationIdx A)) (Ideal.Quotient.mk _ x) = 0 ↔
        Algebra.trace (A' ⧸ Ideal.span {f p ^ k}) (B' ⧸ P' ^ (k * P'.ramificationIdx A'))
          (Ideal.Quotient.mk _ (g x)) = 0 := by
      intro x
      rw [Algebra.trace_eq_of_equiv_equiv
        (RingEquiv.ofBijective _ (locDiffY_bij f (hfc k) fun y => by
          simpa [Ideal.mem_span_singleton] using hf k y))
        (RingEquiv.ofBijective _ (locDiffY_bij g h2 (hg _)))
        (Ideal.Quotient.ringHom_ext (RingHom.ext fun a =>
          congrArg (Ideal.Quotient.mk _) (hfg' a).symm)), map_eq_zero_iff _ (RingEquiv.injective _)]
      rfl
    constructor
    · intro H y hy
      obtain ⟨x, hx⟩ := hg (k * P'.ramificationIdx A') y
      rw [Ideal.Quotient.eq.mpr hx, ← key]
      apply H
      rw [← hg', Ideal.mem_comap, he]
      have := Ideal.sub_mem _ hy (Ideal.pow_le_pow_right (Nat.sub_le _ k) hx)
      simpa using this
    · intro H x hx
      rw [key]
      apply H
      rw [← he, ← Ideal.mem_comap, hg']
      exact hx
end KStar.Ram
