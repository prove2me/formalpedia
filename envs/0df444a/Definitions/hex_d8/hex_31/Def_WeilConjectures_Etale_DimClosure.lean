-- Prove2me | Definitions.hex_d8.hex_31.Def_WeilConjectures_Etale_DimClosure
-- name    : WeilConjectures_Etale_DimClosure
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:24.55767+00:00
-- url     : https://prove2.me/theorems/d8319c4b-58a6-5d29-aa27-54fd7adcb795
-- title:
--   Krull dimension of finite type algebras over a field through Noether normalization
-- statement:
--   Let $k$ be a field and $B$ a $k$-algebra.
--   - $\dim k[X_1,\dots,X_s]=s$; if $k[X_1,\dots,X_s]\to B$ is integral, $\dim B\le s$, with equality (and $\operatorname{trdeg}_kB=s$ for a domain) when it is injective.
--   - For a finite type domain $B$ and $f\ne0$, $\dim B\le\dim B[1/f]$.
--   - For a scheme $X$ locally of finite type over a field $K$, the sections over an affine open are a finite type $K$-algebra.
-- source:
--   Stacks Project, Lemma 0A21 (Varieties, Lemma 33.20.3), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Krull dimension of finite type algebras over a field through Noether normalization -/

set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Algebra

namespace WeilConjectures.Etale.DimClosure

section Alg

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

lemma ringKrullDim_mvPolynomial_fin (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]

lemma ringKrullDim_le_of_integral {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] B)
    (hint : g.IsIntegral) : ringKrullDim B ≤ s := by
  letI := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨fun x ↦ hint x⟩
  rw [← ringKrullDim_mvPolynomial_fin (k := k) s]
  exact Order.krullDim_le_of_strictMono
    (fun q : PrimeSpectrum B ↦ PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin s) k) B) q)
    (fun a b hab ↦ by
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hab ⊢
      exact Ideal.IsIntegral.comap_lt_comap hab)

lemma le_ringKrullDim_of_integral {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] B)
    (hg : Function.Injective g) (hint : g.IsIntegral) : (s : WithBot ℕ∞) ≤ ringKrullDim B := by
  letI := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨fun x ↦ hint x⟩
  obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum (MvPolynomial (Fin s) k))
    (n := s)).1 (le_of_eq (ringKrullDim_mvPolynomial_fin (k := k) s).symm)
  obtain ⟨Q₀, -, hQ₀, hQ₀'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RelSeries.head l).asIdeal (⊥ : Ideal B) (by
      rw [← RingHom.ker_eq_comap_bot]
      exact ((RingHom.injective_iff_ker_eq_bot _).1 hg).le.trans bot_le)
  have : Q₀.LiesOver (RelSeries.head l).asIdeal := ⟨hQ₀'.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q₀
  rw [← hl, ← hL]
  exact Order.LTSeries.length_le_krullDim L

lemma trdeg_eq_of_integral [IsDomain B] {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] B)
    (hg : Function.Injective g) (hint : g.IsIntegral) : trdeg k B = s := by
  letI := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨fun x ↦ hint x⟩
  haveI : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  haveI : FaithfulSMul (MvPolynomial (Fin s) k) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  haveI : FaithfulSMul k (MvPolynomial (Fin s) k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (MvPolynomial.C_injective _ _)
  rw [← trdeg_add_eq k (MvPolynomial (Fin s) k) (A := B),
    trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := B), add_zero,
    MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin]

theorem ringKrullDim_le_away [IsDomain B] [Algebra.FiniteType k B] (f : B) (hf : f ≠ 0) :
    ringKrullDim B ≤ ringKrullDim (Localization.Away f) := by
  have hM : Submonoid.powers f ≤ nonZeroDivisors B :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hf
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away f) hM
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg k B
  obtain ⟨s', g', hg', hint'⟩ := exists_integral_inj_algHom_of_fg k (Localization.Away f)
  have hinj : Function.Injective (IsScalarTower.toAlgHom k B (Localization.Away f)) :=
    IsLocalization.injective (Localization.Away f) hM
  have h3 := trdeg_le_of_injective _ hinj
  rw [trdeg_eq_of_integral g hg hint, trdeg_eq_of_integral g' hg' hint',
    Nat.cast_le] at h3
  calc ringKrullDim B ≤ s := ringKrullDim_le_of_integral g hint
    _ ≤ s' := by exact_mod_cast h3
    _ ≤ _ := le_ringKrullDim_of_integral g' hg' hint'

end Alg

section Geometry

variable {K : Type} [Field K] {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g]

include g in

lemma exists_algebra_finiteType {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ _ : Algebra K Γ(X, V), Algebra.FiniteType K Γ(X, V) := by
  have h := HasRingHomProperty.appLE @LocallyOfFiniteType g ‹_›
    ⟨⊤, isAffineOpen_top (Spec (.of K))⟩ ⟨V, hV⟩ (by simp)
  have hs : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ fun y ↦ ⟨(Scheme.ΓSpecIso (.of K)).hom y, by simp⟩
  exact ⟨(((g.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)).toAlgebra,
    h.comp hs⟩

end Geometry

end WeilConjectures.Etale.DimClosure


