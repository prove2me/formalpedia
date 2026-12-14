-- Prove2me | Definitions.hex_ee.hex_b1.Def_FourCubesMinimum_POLY_Irreducibility_Hilbert
-- name    : FourCubesMinimum_POLY_Irreducibility_Hilbert
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T21:47:42.807439+00:00
-- url     : https://prove2.me/theorems/eeb11e81-db31-5b06-926a-009bdb72eb05
-- title:
--   Specialization and the weak Hilbert property
-- statement:
--   Defines specialization of one family of multivariate variables, the equivalence with a univariate polynomial ring when the second index set is a singleton, and invertible affine substitutions on the parameter variables. The weak Hilbert property in r parameters says that each monic irreducible polynomial over K[t₁,…,tᵣ] admits an integer parameter tuple for which the specialized univariate polynomial is irreducible. Also defines the two-variable polynomial equivalence. Adapted from Tau Ceti, Bastiaan J Braams, Apache-2.0; original attribution remains in the Lean source.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/Hilbert.lean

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

set_option autoImplicit false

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

/-- The **specialization** at `t : ι → R` of polynomials in the variables `ι ⊕ κ`: the
`R`-algebra homomorphism to polynomials in the variables `κ` that substitutes the value `t i`
for the variable `inl i` and keeps each variable `inr k`. -/
noncomputable def specialize (t : ι → R) : MvPolynomial (ι ⊕ κ) R →ₐ[R] MvPolynomial κ R :=
  aeval (Sum.elim (fun i ↦ C (t i)) X)









/-- Polynomials in the variables `ι ⊕ κ`, with `κ` a singleton, as polynomials in one variable
over polynomials in the variables `ι`. -/
noncomputable def sumUniqueAlgEquiv (ι κ R : Type*) [CommSemiring R] [Unique κ] :
    MvPolynomial (ι ⊕ κ) R ≃ₐ[R] Polynomial (MvPolynomial ι R) :=
  AlgEquiv.ofAlgHom (aeval (Sum.elim (fun i ↦ Polynomial.C (X i)) fun _ ↦ Polynomial.X))
    (Polynomial.aevalTower (rename Sum.inl) (X (Sum.inr default)))
    (by ext : 2 <;> simp) (by ext (i | k) : 1 <;> simp [Unique.eq_default])

variable [Unique κ]










section Affine

variable {ι κ K : Type*} [Field K]

/-- For `u ≠ 0`, the **affine substitution** `t_i ↦ v_i + u t_i` of the parameter variables
`inl i`, keeping the variables `inr k`, as an algebra automorphism. -/
noncomputable def paramAffineSubst (u : K) (hu : u ≠ 0) (v : ι → K) :
    MvPolynomial (ι ⊕ κ) K ≃ₐ[K] MvPolynomial (ι ⊕ κ) K :=
  AlgEquiv.ofAlgHom (aeval (Sum.elim (fun i ↦ C (v i) + u • X (Sum.inl i)) (X ∘ Sum.inr)))
    (aeval (Sum.elim (fun i ↦ u⁻¹ • (X (Sum.inl i) - C (v i))) (X ∘ Sum.inr)))
    (by
      ext (i | k) : 1
      · simp [hu]
      · simp)
    (by
      ext (i | k) : 1
      · simp [hu]
      · simp)







end Affine

section Reduction

variable {K : Type*} [Field K] {r s : ℕ}











variable [NumberField K]

/-- The **weak Hilbert property** of a field `K` for `r` parameters: every monic irreducible
`H ∈ K[t₁, …, t_r][y]` has an irreducible specialization `H(t₀, y) ∈ K[y]` at some
`t₀ ∈ ℤ^r`. -/
def WeakHilbertProperty (K : Type*) [Field K] (r : ℕ) : Prop :=
  ∀ H : Polynomial (MvPolynomial (Fin r) K), H.Monic → Irreducible H →
    ∃ t₀ : Fin r → ℤ, Irreducible (H.map (eval fun i ↦ (t₀ i : K)))



variable [NumberField.Chebotarev.DensityInputs K]



















end Reduction

section Induction

variable {K : Type*} [Field K] {r : ℕ}



/-- Polynomials in two variables as polynomials in one variable over polynomials in one
variable: `X 0` is the outer variable and `X 1` the inner one. -/
noncomputable def finTwoAlgEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (Polynomial R) :=
  (finSuccEquiv R 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv R (Fin 1)))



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


