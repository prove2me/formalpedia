-- Prove2me | solution 1 for POLY.MvPolynomial.WeakHilbertProperty.holdsOnProgression_irreducible_map_eval
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:43:59.502942+00:00
-- url     : https://prove2.me/submissions/cdb1b6d4-4eed-45eb-b78c-2bff5058fe6b

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Definitions.hex_e4.hex_8e.Def_FourCubesMinimum_POLY_Irreducibility_HilbertIntegral
import Definitions.hex_82.hex_a6.Def_FourCubesMinimum_POLY_Irreducibility_HilbertKronecker
import Definitions.hex_ee.hex_b1.Def_FourCubesMinimum_POLY_Irreducibility_Hilbert
import Theorems.hex_e8.hex_88.Thm_POLY_MvPolynomial_WeakHilbertProperty_holdsOnSubprogressions_forall_not_isRoot_map_eval
import Theorems.hex_5d.hex_48.Thm_POLY_MvPolynomial_exists_monic_forall_not_isRoot_imp_eval_ne_zero
import Theorems.hex_66.hex_63.Thm_POLY_Polynomial_exists_monic_separable_resolvent

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Properties of integer points holding on arithmetic progressions

A property `P` of points of `ℤ^r` *holds on a progression* if it holds at every `t ≡ b (mod a)`
for some `a ≥ 1` and `b ∈ ℤ^r`, and *holds on subprogressions* if every arithmetic progression
contains one on which it holds. The second notion is stable under finite conjunctions, which is
how the conditions in Hilbert's irreducibility theorem are combined.

## Main definitions

* `POLY.HoldsOnProgression P`: `P` holds on an arithmetic progression.
* `POLY.HoldsOnSubprogressions P`: every arithmetic progression contains one on which `P` holds.

## Main results

* `POLY.holdsOnSubprogressions_forall_mem`: finitely many properties holding on
  subprogressions hold together on subprogressions.
* `POLY.holdsOnSubprogressions_of_forall`: a property whose pullbacks along all affine maps
  `t ↦ b + a t` hold on progressions holds on subprogressions.
-/


namespace POLY

section Progression

variable {r : ℕ}





/-- A property holding on a subprogression of every progression holds on a progression. -/
private theorem HoldsOnSubprogressions.holdsOnProgression {P : (Fin r → ℤ) → Prop}
    (hP : HoldsOnSubprogressions P) : HoldsOnProgression P := by
  obtain ⟨a, ha, -, b, -, h⟩ := hP 1 le_rfl 0
  exact ⟨a, ha, b, h⟩











end Progression

end POLY

end

section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/



/-!
# The resolvent reduction for Hilbert's irreducibility theorem

Let `A` be an integrally closed domain of characteristic zero with fraction field `K`, and let
`F ∈ A[x]` be monic and irreducible over `K`, of degree `n`, with roots `α₁, …, α_n` in a
splitting field `E`. For an integer `c`, the **subset-product resolvent**
`R(y) = ∏_S (y - ∏_{i ∈ S} (c - α_i))`, the product over the proper nonempty sub-multisets `S`
of the roots, has coefficients in `A`. For a suitable `c` the values `∏_{i ∈ S} (c - α_i)` are
pairwise distinct, and then `R` has no root in `K`: a root would be fixed by the Galois group,
so the factor `∏_{i ∈ S} (x - α_i)` of `F` would have coefficients in `K`. Conversely, if a
specialization `F_φ` of `F` under a ring homomorphism `φ : A →+* L` to a field factors with a
monic factor `G` of degree `d`, `0 < d < n`, then `G(c)` is a root of the specialization `R_φ`:
extending `φ` to the integral closure of `A` in `E` identifies the roots of `F_φ` with the
images of the `α_i`. Hence the irreducibility of `F_φ` follows from `R_φ` having no root in `L`.
This reduces Hilbert's irreducibility theorem to its statement for the absence of roots.

## Main definitions

* `POLY.Polynomial.subsetProdResolvent c n M`: the polynomial
  `∏_{0 < d < n} ∏_{S ≤ M, |S| = d} (y - ∏_{a ∈ S} (c - a))`.

## Main results

* `POLY.Polynomial.exists_ringHom_comp_algebraMap_eq`: a homomorphism from a domain to a field
  extends to an integral extension domain, with values in an algebraic closure.
* `POLY.Polynomial.irreducible_integralNormalization_iff`: over a field the integral
  normalization of a nonzero polynomial is irreducible exactly when the polynomial is.
* `POLY.Polynomial.separable_subsetProdResolvent`: the resolvent is separable when the products
  are pairwise distinct.
* `POLY.Polynomial.exists_monic_separable_resolvent` and `POLY.Polynomial.exists_monic_resolvent`:
  the resolvent reduction.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the reduction of irreducibility to the absence of zeros,
  there via Theorem 15; used in the proof of Theorem 46, p. 300).
-/


open Polynomial

namespace POLY.Polynomial

universe u v

variable {T U : Type*} [CommRing T] [CommRing U]















section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]







end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]







end Integral







/-- **The resolvent reduction.** Let `A` be an integrally closed domain of characteristic zero and
`F ∈ A[x]` monic and irreducible over the fraction field of `A`. There is a monic `R ∈ A[y]`
without a root in the fraction field such that, for every ring homomorphism `φ` from `A` to a
field `L`, the specialization of `F` under `φ` is irreducible whenever the specialization of `R`
has no root in `L`. Schinzel, Section 1.9, Lemma 2, p. 77, in the form used on p. 300. -/
private theorem exists_monic_resolvent {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CharZero A] {F : A[X]} (hF : F.Monic)
    (hirr : Irreducible (F.map (algebraMap A (FractionRing A)))) :
    ∃ R : A[X], R.Monic ∧
      (∀ z : FractionRing A, ¬ (R.map (algebraMap A (FractionRing A))).IsRoot z) ∧
      ∀ (L : Type v) [Field L] (φ : A →+* L), (∀ z : L, ¬ (R.map φ).IsRoot z) →
        Irreducible (F.map φ) := by
  obtain ⟨R, hRm, -, hR⟩ := exists_monic_separable_resolvent.{u, v} hF hirr
  exact ⟨R, hRm, hR⟩

/-- Over a field, the integral normalization of a nonzero polynomial `f` is irreducible exactly
when `f` is: it is `f` with its roots scaled by the leading coefficient, up to a constant. -/
private theorem irreducible_integralNormalization_iff {L : Type*} [Field L] {f : L[X]} (hf : f ≠ 0) :
    Irreducible f.integralNormalization ↔ Irreducible f := by
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf
  let e : L[X] ≃* L[X] :=
    { toFun := (·.scaleRoots f.leadingCoeff)
      invFun := (·.scaleRoots f.leadingCoeff⁻¹)
      left_inv := fun p ↦ by simp [← scaleRoots_mul, hl]
      right_inv := fun p ↦ by simp [← scaleRoots_mul, hl]
      map_mul' := fun p q ↦ mul_scaleRoots_of_noZeroDivisors p q _ }
  rw [← irreducible_mul_isUnit (isUnit_C.2 (IsUnit.mk0 _ hl)),
    integralNormalization_mul_C_leadingCoeff]
  exact MulEquiv.irreducible_iff e

end POLY.Polynomial

end

section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/


/-!
# Hilbert's irreducibility theorem

Let `K` be a number field (for instance `ℚ`). Hilbert's irreducibility theorem (synopsis item
5.10) states: if `F₁, …, F_h ∈ K[t₁, …, t_r, x₁, …, x_s]` are irreducible, none of them lying
in `K[t₁, …, t_r]`, and `F₀ ∈ K[t₁, …, t_r]` is nonzero, then there are an integer `a ≥ 1` and
`b ∈ ℤ^r` such that for every `t* ∈ ℤ^r` with `t* ≡ b (mod a)` one has `F₀(t*) ≠ 0` and every
specialization `F_j(t*, x₁, …, x_s)` is irreducible in `K[x₁, …, x_s]`. In particular, an
irreducible `F ∈ K[t][x]` of positive degree in `x` has `F(t₀, x)` irreducible in `K[x]` for
infinitely many integers `t₀`.

The polynomials in the variables `t` and `x` are written as polynomials in the variables
`Fin r ⊕ Fin s`, the left summand carrying the parameters `t` and the right summand the
variables `x`; "not in `K[t₁, …, t_r]`" means not in the image of `MvPolynomial.rename Sum.inl`.
The specialization `t ↦ t*` is `POLY.MvPolynomial.specialize`.

## Main definitions

* `POLY.MvPolynomial.specialize t`: the substitution of the values `t` for the left variables
  of a polynomial in the variables `ι ⊕ κ`.
* `POLY.MvPolynomial.sumUniqueAlgEquiv`: polynomials in the variables `ι ⊕ κ`, `κ` a singleton,
  as polynomials in one variable over polynomials in the variables `ι`.
* `POLY.MvPolynomial.sumAlgEquivRight`: polynomials in the variables `ι ⊕ κ` as polynomials in
  the variables `κ` over polynomials in the variables `ι`.
* `POLY.MvPolynomial.paramAffineSubst`: the affine substitution `t_i ↦ v_i + u t_i` of the
  parameters.
* `POLY.MvPolynomial.WeakHilbertProperty K r`: every monic irreducible `H ∈ K[t₁, …, t_r][y]`
  has an irreducible specialization `H(t₀, y)` with `t₀ ∈ ℤ^r`.
* `POLY.MvPolynomial.finTwoAlgEquiv`: polynomials in two variables as `R[X][X]`.

## Main results

* `POLY.MvPolynomial.exists_prime_forall_not_isRoot_map_eval`: Schinzel's Lemma 2, the absence
  of roots of the specializations of an irreducible monic polynomial on a residue class modulo
  a prime.
* `POLY.MvPolynomial.weakHilbertProperty`: the weak Hilbert property for every number of
  parameters.
* `POLY.MvPolynomial.holdsOnSubprogressions_forall_not_isRoot_map_eval`: the absence of roots
  of the specializations of a monic polynomial without a root in `K(t₁, …, t_r)`.
* `POLY.MvPolynomial.holdsOnProgression_irreducible_map_eval`: the theorem for a single
  polynomial in one variable `x`.
* `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_specialize`: a single polynomial in
  several variables `x` has irreducible specializations on a subprogression of every
  progression.
* `POLY.MvPolynomial.exists_forall_irreducible_specialize`: Hilbert's irreducibility theorem
  over a number field, with an arithmetic progression of specializations.
* `POLY.Polynomial.infinite_setOf_irreducible_map_eval`: the one-parameter, one-variable
  consequence.

## Implementation notes

Everything is reduced to the weak Hilbert property for one parameter
(`POLY.Polynomial.exists_irreducible_map_evalRingHom`, in `POLY.Irreducibility.HilbertIntegral`:
a monic irreducible `F ∈ K[t][x]` has an irreducible specialization `F(t₀, x)` with `t₀ ∈ ℤ`,
proved by a `𝔭`-adic form of Dörge's argument). The theorems along the chain are first proved
for a field with the weak Hilbert property for `r` parameters
(`POLY.MvPolynomial.WeakHilbertProperty`), and the property is then proved by induction on
`r`.

* Schinzel's Lemma 2 (p. 299) follows from the weak Hilbert property; Schinzel instead counts
  points modulo primes of degree one (Theorem F2, p. 504, the Lang–Weil estimate). An
  irreducible specialization `H(t₀, y)` of degree greater than one, scaled to be integral, has
  no root modulo some prime `𝔭` of `𝓞_K` outside any finite set: by Jordan's lemma some
  element of its Galois group fixes no root, and by the Chebotarev density theorem of TauCeti
  (`NumberField.Chebotarev.infinite_frobeniusPrimeSet`) it is a Frobenius element at
  infinitely many primes (`POLY.Polynomial.exists_notMem_forall_eval_notMem`). Then
  `H(t*, y)` has no root in `K` for `t* ≡ t₀` modulo the prime number below `𝔭`.
* The weak Hilbert property for `r + 1` parameters follows from the full theorem for `r`
  parameters and two variables, which gives `c ∈ ℤ^r` with `H(t₁, c, y)` irreducible in
  `K[t₁, y]`, and from the property for one parameter applied to `H(t₁, c, y)`.

* For an irreducible `F ∈ K[t₁, …, t_r][x]` of positive degree in `x`, the integral
  normalization of `F` is monic and irreducible over `K(t₁, …, t_r)`, and the resolvent
  reduction (`POLY.Polynomial.exists_monic_resolvent`) yields a monic polynomial without a root
  in `K(t₁, …, t_r)` whose specializations without a root in `K` certify the irreducibility of
  the specializations of `F`; the vanishing of the leading coefficient is detected by the roots
  of `y² - l² t₁`.
* Schinzel's Lemma 2 gives, for each irreducible monic factor of degree greater than one, a
  residue class modulo a prime not dividing a given modulus; the Chinese remainder theorem
  places it inside any given progression.

* An affine substitution `t ↦ b + a t` of the parameters preserves irreducibility, so a
  polynomial with irreducible specializations on some progression has them on a subprogression
  of every progression; refining progressions successively handles finitely many conditions
  (`POLY.HoldsOnSubprogressions`).
* The condition `F₀(t*) ≠ 0` is the irreducibility of the specialization of the irreducible
  polynomial `F₀(t) x + 1`.
* Kronecker's substitution reduces several variables `x₁, …, x_s` to one
  (`POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map`).

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Definition 21 and Theorem 46, p. 298 (finite extensions of `ℚ`).
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.4.1, p. 65 (one polynomial
  `f(t, x)` over `ℚ`), with Dörge's proof on pp. 65–68.
-/

namespace POLY

namespace MvPolynomial
open _root_.MvPolynomial

variable {ι κ R : Type*} [CommSemiring R]













variable [Unique κ]










section Affine

variable {ι κ K : Type*} [Field K]









end Affine

section Reduction

variable {K : Type*} [Field K] {r s : ℕ}











variable [NumberField K]





variable [NumberField.Chebotarev.DensityInputs K]







/-- The form of `POLY.MvPolynomial.holdsOnProgression_irreducible_map_eval` for a field with the
weak Hilbert property for `r` parameters. -/
theorem _root_.solution
    (hW : WeakHilbertProperty K r) {F : Polynomial (MvPolynomial (Fin r) K)}
    (hF : Irreducible F) (hdeg : 0 < F.natDegree) :
    HoldsOnProgression fun t : Fin r → ℤ ↦ Irreducible (F.map (eval fun i ↦ (t i : K))) := by
  set A := MvPolynomial (Fin r) K
  let _ : NormalizedGCDMonoid A := Classical.arbitrary _
  have hF0 : F ≠ 0 := hF.ne_zero
  have hl : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hF0
  have hl' : algebraMap A (FractionRing A) F.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hl
  have hirr : Irreducible (F.integralNormalization.map (algebraMap A (FractionRing A))) := by
    rw [← Polynomial.integralNormalization_map _ _ hl',
      POLY.Polynomial.irreducible_integralNormalization_iff
        (Polynomial.map_ne_zero_iff (IsFractionRing.injective A _) |>.2 hF0)]
    exact (hF.isPrimitive hdeg.ne').irreducible_iff_irreducible_map_fraction_map.1 hF
  obtain ⟨R, hRm, hRK, hR⟩ :=
    POLY.Polynomial.exists_monic_resolvent (Polynomial.monic_integralNormalization hF0) hirr
  obtain ⟨Q, hQm, hQK, hQ⟩ := exists_monic_forall_not_isRoot_imp_eval_ne_zero hl
  obtain ⟨a, ha, b, h⟩ := (hW.holdsOnSubprogressions_forall_not_isRoot_map_eval (hRm.mul hQm)
    fun z hz ↦ by
      rw [Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hz
      exact hz.elim (hRK z) (hQK z)).holdsOnProgression
  refine ⟨a, ha, b, fun t ht ↦ ?_⟩
  have hRQ (z : K) : ¬ (R.map (eval fun i ↦ (t i : K))).IsRoot z ∧
      ¬ (Q.map (eval fun i ↦ (t i : K))).IsRoot z := by
    have := h t ht z
    rwa [Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, not_or] at this
  have hlt := hQ _ fun z ↦ (hRQ z).2
  have := hR K _ fun z ↦ (hRQ z).1
  rwa [← Polynomial.integralNormalization_map _ _ hlt,
    POLY.Polynomial.irreducible_integralNormalization_iff] at this
  intro h0
  rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlt, h0,
    Polynomial.leadingCoeff_zero] at hlt
  exact hlt rfl











end Reduction

section Induction

variable {K : Type*} [Field K] {r : ℕ}







variable [NumberField K] [NumberField.Chebotarev.DensityInputs K]



end Induction

end MvPolynomial

namespace MvPolynomial

open _root_.MvPolynomial

section Theorem

variable {K : Type*} [Field K] [NumberField K] [NumberField.Chebotarev.DensityInputs K] {r s : ℕ}





















end Theorem



end MvPolynomial

namespace Polynomial

open _root_.Polynomial



end Polynomial

end POLY

end
