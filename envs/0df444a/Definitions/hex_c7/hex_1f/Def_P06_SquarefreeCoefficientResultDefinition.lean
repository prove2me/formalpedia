-- Prove2me | Definitions.hex_c7.hex_1f.Def_P06_SquarefreeCoefficientResultDefinition
-- name    : P06_SquarefreeCoefficientResultDefinition
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T14:19:07.106307+00:00
-- url     : https://prove2.me/theorems/c71f64d5-ed3b-5adc-b32d-6ab9a2eea7d5
-- title:
--   Squarefree coefficients of row-linear products
-- statement:
--   A finite-variable multivariate polynomial setup whose fullMultiIndex has exponent exactly one at every Fin n variable. It states the general row-linear-product coefficient/permanent identity and, conditionally on characteristic two, the squared-entry row product coefficient/determinant-square identity.
-- source:
--   P06-02:20261218T074321Z:01

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

noncomputable section

namespace P06SquarefreeCoefficient

abbrev Poly (R : Type) [CommRing R] (n : Nat) := MvPolynomial (Fin n) R
abbrev SqMatrix (R : Type) [CommRing R] (n : Nat) := Matrix (Fin n) (Fin n) R

/-- The exponent vector of the monomial containing each variable exactly once. -/
def fullMultiIndex (n : Nat) : Fin n →₀ Nat :=
  Finsupp.indicator Finset.univ (fun _ _ => 1)

def rowLinearForm {R : Type} [CommRing R] {n : Nat}
    (A : SqMatrix R n) (i : Fin n) : Poly R n :=
  ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j

def rowLinearProduct {R : Type} [CommRing R] {n : Nat} (A : SqMatrix R n) : Poly R n :=
  ∏ i : Fin n, rowLinearForm A i

def squaredRowLinearForm {R : Type} [CommRing R] {n : Nat}
    (W : SqMatrix R n) (i : Fin n) : Poly R n :=
  ∑ j : Fin n, MvPolynomial.C (W i j ^ 2) * MvPolynomial.X j

def squaredRowLinearProduct {R : Type} [CommRing R] {n : Nat}
    (W : SqMatrix R n) : Poly R n :=
  ∏ i : Fin n, squaredRowLinearForm W i

end P06SquarefreeCoefficient

def P06_SquarefreeCoefficientResultDefinition
    (R : Type) [CommRing R] (n : Nat)
    (A W : P06SquarefreeCoefficient.SqMatrix R n) : Prop :=
  MvPolynomial.coeff (P06SquarefreeCoefficient.fullMultiIndex n)
      (P06SquarefreeCoefficient.rowLinearProduct A) = A.permanent ∧
    (∀ hchar : ∀ a : R, a + a = 0,
      MvPolynomial.coeff (P06SquarefreeCoefficient.fullMultiIndex n)
        (P06SquarefreeCoefficient.squaredRowLinearProduct W) = W.det ^ 2)


