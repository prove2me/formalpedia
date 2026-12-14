-- Prove2me | Definitions.hex_82.hex_a6.Def_FourCubesMinimum_POLY_Irreducibility_HilbertKronecker
-- name    : FourCubesMinimum_POLY_Irreducibility_HilbertKronecker
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:43:04.27483+00:00
-- url     : https://prove2.me/theorems/82a611c6-ae41-5022-bc9c-272335a196e7
-- title:
--   Kronecker substitution, partial inverse and factors
-- statement:
--   Defines the algebra homomorphism xᵢ↦X^{eᵢ}, the inverse candidate on a prescribed finite support T obtained by extracting the coefficient of X^{Σeᵢdᵢ} for each d in T, and the multiset of positive-degree irreducible factors of the substituted polynomial over a factorial domain. Adapted from Tau Ceti, Bastiaan J Braams, Apache-2.0; original source attribution is retained.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertKronecker.lean

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Kronecker's reduction for Hilbert's irreducibility theorem

The Kronecker substitution `x_k ↦ X ^ e_k` reduces irreducibility questions for polynomials in
several variables `x₁, …, x_s` to one variable. If `F` is irreducible over a factorial domain
`R` and its specialization `F_t` under a ring homomorphism `R →+* K` to a field factors as
`a * b`, then the Kronecker substitution of `a` is, up to a constant, the specialization of a
subproduct `P` of the irreducible factors of the Kronecker substitution `G` of `F`, provided those
factors stay irreducible. Inverting the substitution, `F_t` is then a multiple of the
specialization of `kroneckerInv P * kroneckerInv Q`, with `Q` the complementary subproduct; this
excludes `t` outside the zero set of a nonzero coefficient minor unless `F` itself is
proportional to `kroneckerInv P * kroneckerInv Q`, which by irreducibility forces one factor to be
constant. Hence Hilbert's irreducibility theorem in one variable `x`, together with the
nonvanishing of nonzero parameter polynomials, implies the theorem in several variables.

## Main definitions

* `POLY.MvPolynomial.kronecker e`: the Kronecker substitution `x_k ↦ X ^ e_k`.
* `POLY.MvPolynomial.kroneckerInv T e`: its left inverse on polynomials supported in `T`.
* `POLY.MvPolynomial.kroneckerFactors e F`: the irreducible factors of positive degree of the
  Kronecker substitution of `F`.

## Main results

* `POLY.exists_le_associated_of_mul_associated_prod`: splitting a product of primes between two
  factors.
* `POLY.MvPolynomial.irreducible_map_of_kronecker`: the pointwise reduction.
* `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map`: the reduction for properties
  holding on subprogressions.

## Implementation notes

The separating weight `e` is provided by TauCeti (`Finsupp.exists_injOn_weight`), and the
inversion of the substitution on separated supports by TauCeti's
`MvPolynomial.coeff_aeval_X_pow_weight`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 4.4, proof of Theorem 46 (the reduction to one variable by Kronecker's
  substitution).
-/


namespace POLY



namespace MvPolynomial

open _root_.MvPolynomial Finsupp

section Kronecker

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The **Kronecker substitution** `x_k ↦ X ^ e_k` from polynomials in the variables `σ` to
polynomials in one variable; it sends the monomial `c x^d` to `c X ^ (weight e d)`. -/
noncomputable def kronecker (e : σ → ℕ) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun k ↦ Polynomial.X ^ e k

/-- A left inverse of the Kronecker substitution on the polynomials supported in `T`, when
`weight e` is injective on `T`: the coefficient of `x^d`, `d ∈ T`, is that of `X ^ (weight e d)`.
-/
noncomputable def kroneckerInv (T : Finset (σ →₀ ℕ)) (e : σ → ℕ) (q : Polynomial R) :
    MvPolynomial σ R :=
  ∑ d ∈ T, monomial d (q.coeff (weight e d))













end Kronecker

section Proportional

variable {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}



variable [UniqueFactorizationMonoid R]



end Proportional

section Reduction

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  {s : ℕ}

/-- The irreducible factors of positive degree of the Kronecker substitution of `F`. -/
noncomputable def kroneckerFactors (e : Fin s → ℕ) (F : MvPolynomial (Fin s) R) :
    Multiset (Polynomial R) :=
  (UniqueFactorizationMonoid.factors (kronecker e F)).filter (0 < ·.natDegree)







end Reduction

end MvPolynomial

end POLY


