-- Prove2me | Definitions.hex_39.hex_ff.Def_Polynomial_TruncationLocalizationEquiv
-- name    : Polynomial_TruncationLocalizationEquiv
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:26.745893+00:00
-- url     : https://prove2.me/theorems/39ff0ed8-985a-5a34-a81e-4cd480548310
-- title:
--   Truncating $R[t]_{(\mathfrak m,t)}$ gives $R[t]/(t^{n+1})$
-- statement:
--   For a local ring $R$, `truncationLocalizationEquiv R n` is an $R[t]$-algebra isomorphism $R[t]_{(\mathfrak m,t)}/(t^{n+1})\cong R[t]/(t^{n+1})$. The file also proves that the class of $p$ in $R[t]/(t^{n+1})$ is $p(0)+t\,q$ for some $q$, and that a class is a unit iff its constant term is a unit in $R$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 32.4 (tag 0AMG), p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_57.hex_b7.Def_Polynomial_PolynomialLocalTruncation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Truncating $R[t]_{(\mathfrak m,t)}$ gives $R[t]/(t^{n+1})$ -/

set_option autoImplicit false

noncomputable section

universe u

namespace Polynomial

theorem truncation_mk_decomposition
    (R : Type u) [CommRing R] (n : ℕ) (p : R[X]) :
    ∃ q : R[X], Ideal.Quotient.mk (truncationIdeal R n) p =
      Ideal.Quotient.mk (truncationIdeal R n) (C (p.coeff 0)) +
        Ideal.Quotient.mk (truncationIdeal R n) (X : R[X]) *
          Ideal.Quotient.mk (truncationIdeal R n) q := by
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := p)
  have hp : p = C (p.coeff 0) + X * q := by
    calc
      p = (p - C (p.coeff 0)) + C (p.coeff 0) := (sub_add_cancel _ _).symm
      _ = X * q + C (p.coeff 0) := congrArg (fun z : R[X] ↦ z + C (p.coeff 0)) hq
      _ = C (p.coeff 0) + X * q := add_comm _ _
  refine ⟨q, ?_⟩
  exact (congrArg (Ideal.Quotient.mk (truncationIdeal R n)) hp).trans
    (by rw [map_add, map_mul])

theorem truncation_isUnit_iff (R : Type u) [CommRing R] (n : ℕ)
    (z : truncationRing R n) :
    IsUnit z ↔ IsUnit (truncationAugmentation R n z) := by
  constructor
  · exact fun h ↦ h.map (truncationAugmentation R n)
  · intro h
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change IsUnit (p.coeff 0) at h
    obtain ⟨q, hq⟩ := truncation_mk_decomposition R n p
    have ht : (Ideal.Quotient.mk (truncationIdeal R n) (X : R[X])) ^ (n + 1) = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hnil : IsNilpotent
        (Ideal.Quotient.mk (truncationIdeal R n) (X : R[X]) *
          Ideal.Quotient.mk (truncationIdeal R n) q) := by
      refine ⟨n + 1, ?_⟩
      rw [mul_pow, ht, zero_mul]
    have hc : IsUnit (Ideal.Quotient.mk (truncationIdeal R n) (C (p.coeff 0))) :=
      (h.map C).map (Ideal.Quotient.mk (truncationIdeal R n))
    rw [hq]
    exact hnil.isUnit_add_left_of_commute hc (Commute.all _ _)

/-- The `R[X]`-algebra isomorphism `R[X]_(𝔪,X) ⧸ (X^(n+1)) ≃ R[X] ⧸ (X^(n+1))`. -/
noncomputable def truncationLocalizationEquiv
    (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    (originPolynomialLocalization R ⧸
      (truncationIdeal R n).map (algebraMap R[X] (originPolynomialLocalization R)))
      ≃ₐ[R[X]] truncationRing R n := by
  let I := truncationIdeal R n
  let L := originPolynomialLocalization R
  let J := I.map (algebraMap R[X] L)
  have hu : ∀ y : (originPolynomialIdeal R).primeCompl,
      IsUnit (Ideal.Quotient.mk I (y : R[X])) := by
    intro y
    apply (truncation_isUnit_iff R n _).mpr
    have hy : ¬ ((y : R[X]).coeff 0 ∈ IsLocalRing.maximalIdeal R) := y.2
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hy
    exact hy
  let g : L →+* truncationRing R n := IsLocalization.lift hu
  have hg : J ≤ RingHom.ker g := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change g (algebraMap R[X] L p) = 0
    rw [IsLocalization.lift_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  let φ : (L ⧸ J) →+* truncationRing R n := Ideal.Quotient.lift J g hg
  let ψ : truncationRing R n →+* (L ⧸ J) :=
    Ideal.quotientMap J (algebraMap R[X] L) Ideal.le_comap_map
  have hφ : ∀ p : R[X], φ (Ideal.Quotient.mk J (algebraMap R[X] L p)) = Ideal.Quotient.mk I p :=
    fun p ↦ IsLocalization.lift_eq hu p
  have hψ : ∀ p : R[X], ψ (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J (algebraMap R[X] L p) :=
    fun p ↦ Ideal.quotientMap_mk
  have h₁ : φ.comp ψ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hψ, hφ]
  have h₂ : ψ.comp φ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (originPolynomialIdeal R).primeCompl
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hφ, hψ]
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom φ ψ h₁ h₂) ?_
  exact hφ

end Polynomial


