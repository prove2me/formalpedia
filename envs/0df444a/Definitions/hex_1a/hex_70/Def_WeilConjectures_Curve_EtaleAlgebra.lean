-- Prove2me | Definitions.hex_1a.hex_70.Def_WeilConjectures_Curve_EtaleAlgebra
-- name    : WeilConjectures_Curve_EtaleAlgebra
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:58:33.676051+00:00
-- url     : https://prove2.me/theorems/1a70bf26-00c7-4563-8b98-6de41311e78e
-- title:
--   Étale algebras over rings whose localizations are discrete valuation rings: localizations, domains and Dedekind domains
-- statement:
--   - Let $A\to B$ be étale with $A$ noetherian, $\mathfrak q\subseteq B$ a prime over $\mathfrak p\subseteq A$. Then $\mathfrak m_{A_{\mathfrak p}}B_{\mathfrak q}=\mathfrak m_{B_{\mathfrak q}}$, and if $A_{\mathfrak p}$ is a discrete valuation ring, so is $B_{\mathfrak q}$ (flat and unramified, by `DVRUnramified`).
--   - Let $B$ be a noetherian ring all of whose localizations at maximal ideals are domains. Then $B$ is reduced, every minimal prime contained in a maximal ideal $Q$ is the kernel of $B\to B_Q$, and every prime $P$ has a basic open neighbourhood $D(s)$, $s\notin P$, with $B[1/s]$ a domain.
--   - A noetherian domain whose localizations at maximal ideals are discrete valuation rings is a Dedekind domain.
--   - Let $A\to B$ be étale with $A$ a Dedekind domain and $\mathfrak q$ a prime of $B$: $B_{\mathfrak q}$ is a field if $\mathfrak q\cap A=0$, a discrete valuation ring otherwise; in all cases a domain. If $B$ is a domain, it is a Dedekind domain.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ad.hex_b2.Def_WeilConjectures_Curve_DVRUnramified

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale algebras over rings whose localizations are discrete valuation rings: localizations, domains and Dedekind domains -/

open IsLocalRing

namespace WeilConjectures.Curve

section Local

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
  [IsNoetherianRing A] (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]

omit [IsNoetherianRing A] in

lemma map_maximalIdeal_localization :
    letI := Localization.AtPrime.algebraOfLiesOver p q
    (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
      maximalIdeal (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  have h2 := ((Algebra.isUnramifiedAt_iff_map_eq A p q).mp inferInstance).2
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact h2

theorem isDVR_localization_of_etale [IsDomain (Localization.AtPrime p)]
    [IsDiscreteValuationRing (Localization.AtPrime p)] :
    ∃ _ : IsDomain (Localization.AtPrime q), IsDiscreteValuationRing (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  exact isDVR_of_flat_of_map_maximalIdeal (map_maximalIdeal_localization p q)

end Local

section Dedekind

variable (k : Type*) [Field k] [IsAlgClosed k] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [Algebra.FiniteType k A]
  [Algebra.Etale A B]

end Dedekind

section LocalIntegral

variable {B : Type*} [CommRing B] [IsNoetherianRing B]
  (hB : ∀ (Q : Ideal B) [Q.IsMaximal], IsDomain (Localization.AtPrime Q))

include hB

omit [IsNoetherianRing B] in

lemma isReduced_of_localization_isDomain : IsReduced B :=
  ⟨fun x ⟨n, hx⟩ ↦ eq_zero_of_localization x fun Q hQ ↦ by
    have := hB Q
    exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hx, map_zero]⟩⟩

omit [IsNoetherianRing B] in

lemma minimalPrime_eq_ker {Q : Ideal B} [hQ : Q.IsMaximal] {p : Ideal B} (hp : p ∈ minimalPrimes B)
    (hpQ : p ≤ Q) : p = RingHom.ker (algebraMap B (Localization.AtPrime Q)) := by
  have := hB Q
  have hN : (RingHom.ker (algebraMap B (Localization.AtPrime Q))).IsPrime := RingHom.ker_isPrime _
  have hNp : RingHom.ker (algebraMap B (Localization.AtPrime Q)) ≤ p := by
    intro x hx
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff Q.primeCompl] at hx
    obtain ⟨⟨u, hu⟩, hux⟩ := hx
    have hp' : p.IsPrime := hp.1.1
    rcases hp'.mem_or_mem (show u * x ∈ p by rw [hux]; exact p.zero_mem) with h | h
    · exact absurd (hpQ h) hu
    · exact h
  exact le_antisymm (hp.2 ⟨hN, bot_le⟩ hNp) hNp

theorem exists_isDomain_away (P : Ideal B) [hP : P.IsPrime] :
    ∃ s ∉ P, IsDomain (Localization.Away s) := by
  classical
  have hred := isReduced_of_localization_isDomain hB
  obtain ⟨Q, hQ, hPQ⟩ := Ideal.exists_le_maximal P hP.ne_top
  obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ P)
  have hfin : (minimalPrimes B).Finite := (⊥ : Ideal B).finite_minimalPrimes_of_isNoetherianRing
  let T := hfin.toFinset.erase p
  have hJ : ¬ T.inf id ≤ P := by
    intro h
    obtain ⟨q, hqT, hqP⟩ := (Ideal.IsPrime.inf_le' hP).1 h
    have hq : q ∈ minimalPrimes B := hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hqT)
    have h1 := minimalPrime_eq_ker hB hq (hqP.trans hPQ)
    have h2 := minimalPrime_eq_ker hB hp (hpP.trans hPQ)
    exact Finset.ne_of_mem_erase hqT (h1.trans h2.symm)
  obtain ⟨s, hsJ, hsP⟩ := SetLike.not_le_iff_exists.1 hJ
  have hsp : s ∉ p := fun h ↦ hsP (hpP h)

  have hkey : ∀ a ∈ p, s * a = 0 := by
    intro a ha
    apply IsNilpotent.eq_zero
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    intro J hJ'
    have hJp : Ideal.IsPrime J := hJ'
    obtain ⟨q, hq, hqJ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ J)
    apply hqJ
    by_cases hqp : q = p
    · subst hqp; exact q.mul_mem_left s ha
    · have hqT : q ∈ T := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
      exact q.mul_mem_right a (Finset.inf_le (f := id) hqT hsJ)
  have hp' : p.IsPrime := hp.1.1
  refine ⟨s, hsP, ?_⟩
  have hnt : Nontrivial (Localization.Away s) := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    have h1 : algebraMap B (Localization.Away s) 1 = 0 := by rw [map_one]; exact h.symm
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers s)] at h1
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := h1
    simp only [mul_one] at hk
    exact hsp (hp'.mem_of_pow_mem k (hk ▸ p.zero_mem))
  have : NoZeroDivisors (Localization.Away s) := ⟨fun {x y} hxy ↦ by
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
    obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hxy
    have hab : (s ^ k * a) * b ∈ p := by rw [mul_assoc]; exact hk ▸ p.zero_mem
    rcases hp'.mem_or_mem hab with h | h
    · left
      rcases hp'.mem_or_mem h with h' | h'
      · exact absurd (hp'.mem_of_pow_mem k h') hsp
      · rw [IsLocalization.mk'_eq_zero_iff]
        exact ⟨⟨s, 1, pow_one s⟩, hkey a h'⟩
    · right
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨s, 1, pow_one s⟩, hkey b h⟩⟩
  exact NoZeroDivisors.to_isDomain _

end LocalIntegral

section DedekindBase

theorem isDedekindDomain_of_isDVR_maximal {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R]
    (h : ∀ (m : Ideal R) [m.IsMaximal], IsDiscreteValuationRing (Localization.AtPrime m)) :
    IsDedekindDomain R := by
  have : IsDedekindDomainDvr R := by
    refine ⟨fun P hP0 hP ↦ ?_⟩
    obtain ⟨Q, hQ, hPQ⟩ := Ideal.exists_le_maximal P hP.ne_top
    have hQdvr := h Q
    have hdisj : Disjoint (Q.primeCompl : Set R) P := by
      rw [Set.disjoint_left]
      intro x hx hxP
      exact hx (hPQ hxP)
    have hPmap : (P.map (algebraMap R (Localization.AtPrime Q))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ P hP hdisj
    have hPne : P.map (algebraMap R (Localization.AtPrime Q)) ≠ ⊥ := by
      obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
      intro h'
      have : algebraMap R (Localization.AtPrime Q) x = 0 := by
        rw [← Ideal.mem_bot, ← h']
        exact Ideal.mem_map_of_mem _ hxP
      exact hx0 ((IsLocalization.injective (Localization.AtPrime Q)
        (Q.primeCompl_le_nonZeroDivisors)) (this.trans (map_zero _).symm))
    have hmax : P.map (algebraMap R (Localization.AtPrime Q)) =
        maximalIdeal (Localization.AtPrime Q) :=
      ((hPmap.isMaximal hPne).eq_of_le (maximalIdeal.isMaximal _).ne_top
        (le_maximalIdeal hPmap.ne_top))
    have hPQ' : P = Q := by
      rw [← IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl (Localization.AtPrime Q) hP
        hdisj, hmax, Localization.AtPrime.under_maximalIdeal]
    subst hPQ'
    exact hQdvr
  infer_instance

end DedekindBase

section EtaleOverDedekind

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
  [IsDedekindDomain A] (q : Ideal B) [q.IsPrime]

lemma isField_localization_of_under_eq_bot (hq : q.under A = ⊥) :
    IsField (Localization.AtPrime q) := by
  have : q.LiesOver (⊥ : Ideal A) := ⟨hq.symm⟩
  have hmap := map_maximalIdeal_localization (⊥ : Ideal A) q
  let := Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal A) q
  have : maximalIdeal (Localization.AtPrime (⊥ : Ideal A)) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
  rw [this, Ideal.map_bot] at hmap
  exact (isField_iff_maximalIdeal_eq).2 hmap.symm

theorem isDVR_localization_of_under_ne_bot (hq : q.under A ≠ ⊥) :
    ∃ _ : IsDomain (Localization.AtPrime q), IsDiscreteValuationRing (Localization.AtPrime q) := by
  have hp : (q.under A).IsPrime := Ideal.IsPrime.under A q
  have : (q.under A).IsMaximal := hp.isMaximal hq
  have : q.LiesOver (q.under A) := ⟨rfl⟩
  have : IsDiscreteValuationRing (Localization.AtPrime (q.under A)) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq _
  exact isDVR_localization_of_etale (q.under A) q

include A in

theorem isDomain_localization_of_etale : IsDomain (Localization.AtPrime q) := by
  by_cases hq : q.under A = ⊥
  · exact (isField_localization_of_under_eq_bot q hq).isDomain
  · obtain ⟨h, -⟩ := isDVR_localization_of_under_ne_bot (A := A) q hq
    exact h

include A in

theorem isDedekindDomain_of_etale' [IsDomain B] : IsDedekindDomain B := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : IsDedekindDomainDvr B := by
    refine ⟨fun P hP0 hP ↦ ?_⟩
    by_cases hq : P.under A = ⊥
    · exfalso
      have hF := isField_localization_of_under_eq_bot (A := A) P hq
      have hm : maximalIdeal (Localization.AtPrime P) = ⊥ := (isField_iff_maximalIdeal_eq).1 hF
      have h1 := Localization.AtPrime.under_maximalIdeal (I := P)
      rw [hm] at h1
      apply hP0
      rw [← h1]
      exact Ideal.comap_bot_of_injective _
        (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors)
    · obtain ⟨_, h⟩ := isDVR_localization_of_under_ne_bot (A := A) P hq
      exact h
  infer_instance

end EtaleOverDedekind

end WeilConjectures.Curve


