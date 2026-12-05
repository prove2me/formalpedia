-- Prove2me | Definitions.hex_55.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKChartFlatCoordinateList
-- name    : WeilConjectures_PoincareDuality_TraceFKChartFlatCoordinateList
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:39.51016+00:00
-- url     : https://prove2.me/theorems/55fa6f7a-0cf0-5726-ac53-3bed8363fcfa
-- title:
--   The coordinate functions of a polynomial ring form a regular sequence, also locally at the origin
-- statement:
--   Let $R$ be a commutative ring and $n\in\mathbb N$.
--   - The list of variables $X_1,\dots,X_n$ is a weakly regular sequence in $R[X_1,\dots,X_n]$ (by induction, using $R[X]/(X)\cong R$ and transport along ring isomorphisms), and is regular in the localization at any prime containing all $X_i$.
--   - `chartFlat_originPoint`: for $R$ a domain, the prime $\ker(\text{constant coefficient})$ of $R[X_1,\dots,X_n]$, where the variables are regular.
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Regular.Flat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The coordinate functions of a polynomial ring form a regular sequence, also locally at the origin -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open RingTheory.Sequence
open scoped Pointwise

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem chartFlat_weaklyRegular_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (rs : List R) :
    IsWeaklyRegular R rs ↔ IsWeaklyRegular S (rs.map e) := by
  apply e.toAddEquiv.isWeaklyRegular_congr
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro r _ x
  change e (r * x) = e r * e x
  exact e.map_mul r x

private def chartFlat_polynomialXQuotientEquiv
    (R : Type*) [CommRing R] :
    QuotSMulTop (Polynomial.X : Polynomial R) (Polynomial R) ≃+* R :=
  (Ideal.quotEquivOfEq (show
      (Polynomial.X : Polynomial R) • (⊤ : Ideal (Polynomial R)) =
        Ideal.span ({Polynomial.X - Polynomial.C (0 : R)} : Set (Polynomial R)) by
      simp [← Submodule.ideal_span_singleton_smul])).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : R)).toRingEquiv

private theorem chartFlat_polynomialXQuotientEquiv_mk
    (R : Type*) [CommRing R] (p : Polynomial R) :
    chartFlat_polynomialXQuotientEquiv R
      (Ideal.Quotient.mk
        ((Polynomial.X : Polynomial R) • (⊤ : Ideal (Polynomial R))) p) =
      p.eval 0 := by
  simpa only [chartFlat_polynomialXQuotientEquiv,
    RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv] using
    (Polynomial.quotientSpanXSubCAlgEquiv_mk (0 : R) p)

private theorem chartFlat_weaklyRegular_polynomial_cons
    {R : Type*} [CommRing R] (rs : List R) (hr : IsWeaklyRegular R rs) :
    IsWeaklyRegular (Polynomial R)
      ((Polynomial.X : Polynomial R) :: rs.map Polynomial.C) := by
  let e := chartFlat_polynomialXQuotientEquiv R
  have hc (r : R)
      (z : QuotSMulTop (Polynomial.X : Polynomial R) (Polynomial R)) :
      e ((Polynomial.C r) • z) = r • e z := by
    change e ((Ideal.Quotient.mk _ (Polynomial.C r)) * z) = r * e z
    rw [map_mul, chartFlat_polynomialXQuotientEquiv_mk, Polynomial.eval_C]
  have htail : IsWeaklyRegular
      (QuotSMulTop (Polynomial.X : Polynomial R) (Polynomial R))
      (rs.map Polynomial.C) := by
    apply (e.toAddEquiv.isWeaklyRegular_congr
      (List.forall₂_map_left_iff.mpr
        (List.forall₂_same.mpr (fun r _ z ↦ hc r z)))).mpr
    exact hr
  apply IsWeaklyRegular.cons _ htail
  intro p q hpq
  exact (Polynomial.isRegular_X (R := R)).1 hpq

theorem chartFlat_coordinateList_weaklyRegular
    (R : Type*) [CommRing R] (n : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin n) R)
      (List.ofFn (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R))) := by
  induction n with
  | zero =>
      simpa only [List.ofFn_zero] using
        (IsWeaklyRegular.nil (MvPolynomial (Fin 0) R) (MvPolynomial (Fin 0) R))
  | succ n ih =>
      let e := (MvPolynomial.finSuccEquiv R n).toRingEquiv
      apply (chartFlat_weaklyRegular_ringEquiv e _).mpr
      have hp := chartFlat_weaklyRegular_polynomial_cons
        (List.ofFn (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R))) ih
      simpa only [List.ofFn_succ, List.map_cons, List.map_ofFn, Function.comp_def, e,
        AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
        MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ] using hp

theorem chartFlat_coordinateList_regular_atPrime
    (R : Type*) [CommRing R] (n : ℕ)
    (p : PrimeSpectrum (MvPolynomial (Fin n) R))
    (hp : ∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ∈ p.asIdeal) :
    IsRegular (Localization.AtPrime p.asIdeal)
      ((List.ofFn (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R))).map
        (algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime p.asIdeal))) := by
  apply IsWeaklyRegular.isRegular_of_isLocalization_of_mem
    (S := Localization.AtPrime p.asIdeal) (p := p.asIdeal)
    (reg := chartFlat_coordinateList_weaklyRegular R n)
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact hp i

/-- The prime `(X₁, …, Xₙ)` of `R[X₁, …, Xₙ]`, kernel of the constant coefficient. -/
def chartFlat_originPoint
    (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    PrimeSpectrum (MvPolynomial (Fin n) R) :=
  ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) R →+* R),
    RingHom.ker_isPrime _⟩

theorem chartFlat_coordinateList_regular_atOrigin
    (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    let p := chartFlat_originPoint R n
    IsRegular (Localization.AtPrime p.asIdeal)
      ((List.ofFn (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R))).map
        (algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime p.asIdeal))) := by
  apply chartFlat_coordinateList_regular_atPrime R n
    (chartFlat_originPoint R n)
  intro i
  change MvPolynomial.constantCoeff (MvPolynomial.X i : MvPolynomial (Fin n) R) = 0
  exact MvPolynomial.constantCoeff_X R i

end WeilConjectures.PoincareDuality.TraceFK


