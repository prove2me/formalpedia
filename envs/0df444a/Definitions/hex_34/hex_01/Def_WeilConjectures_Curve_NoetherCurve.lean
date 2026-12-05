-- Prove2me | Definitions.hex_34.hex_01.Def_WeilConjectures_Curve_NoetherCurve
-- name    : WeilConjectures_Curve_NoetherCurve
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:15.286833+00:00
-- url     : https://prove2.me/theorems/3401be44-3b21-5c40-8d08-94b07954547e
-- title:
--   A Noether normalization of a Dedekind domain that is not a field has one variable
-- statement:
--   If a domain has a nonzero prime, its Krull dimension is at least $1$. If $A$ is a Dedekind domain with a nonzero prime and $k[X_1,\dots,X_s]\to A$ is an injective finite $k$-algebra map, then $s=1$.
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A Noether normalization of a Dedekind domain that is not a field has one variable -/

noncomputable section

open Polynomial

namespace WeilConjectures.Curve

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

lemma one_le_of_ne_bot {R : Type*} [CommRing R] [IsDomain R] (q : Ideal R) [q.IsPrime]
    (hq : q ≠ ⊥) : 1 ≤ ringKrullDim R := by
  have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < ⟨q, inferInstance⟩ :=
    lt_of_le_of_ne bot_le fun h ↦ hq (congrArg PrimeSpectrum.asIdeal h).symm
  exact Order.one_le_krullDim_iff.2 ⟨_, _, hlt⟩

theorem eq_one_of_finite_inj [IsDedekindDomain A] {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hg : Function.Injective g) (hfin : g.Finite) (Q : Ideal A) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    s = 1 := by
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨fun x ↦ hfin.to_isIntegral x⟩
  have hdim : ringKrullDim (MvPolynomial (Fin s) k) = s := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  apply le_antisymm
  · obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum (MvPolynomial (Fin s) k))
      (n := s)).1 (le_of_eq hdim.symm)
    obtain ⟨Q₀, -, hQ₀, hQ₀'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (RelSeries.head l).asIdeal (⊥ : Ideal A) (by
        rw [← RingHom.ker_eq_comap_bot]
        exact ((RingHom.injective_iff_ker_eq_bot _).1 hg).le.trans bot_le)
    have : Q₀.LiesOver (RelSeries.head l).asIdeal := ⟨hQ₀'.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q₀
    have h1 : ringKrullDim A ≤ 1 := Ring.krullDimLE_iff.1 inferInstance
    have h2 : (s : WithBot ℕ∞) ≤ ringKrullDim A := by
      rw [← hl, ← hL]
      exact Order.LTSeries.length_le_krullDim L
    have := h2.trans h1
    exact_mod_cast this
  · obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
    have hne : Q.comap (algebraMap (MvPolynomial (Fin s) k) A) ≠ ⊥ :=
      Ideal.comap_ne_bot_of_integral_mem hx0 hxQ (Algebra.IsIntegral.isIntegral x)
    have := one_le_of_ne_bot _ hne
    rw [hdim] at this
    exact_mod_cast this

end WeilConjectures.Curve


