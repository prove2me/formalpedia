-- Prove2me | Definitions.hex_d5.hex_ec.Def_P06_WeightedSymmetricDeterminantBridgeDefinition
-- name    : P06_WeightedSymmetricDeterminantBridgeDefinition
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:43:24.102855+00:00
-- url     : https://prove2.me/theorems/d5ec3ba4-9a42-5592-93d2-c379d275b178
-- title:
--   Weighted symmetric determinant bridge
-- statement:
--   The exact determinant factorization and diagonal-entry identities for W·diag(X)·Wᵀ over a commutative ring.
-- source:
--   P06 affine-norm research candidate P06-02:20261218T074321Z:01; weighted symmetric operator bridge for M = W·diag(X)·Wᵀ.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

noncomputable section

namespace P06WeightedSymmetricDeterminantBridge

abbrev Poly (R : Type) [CommRing R] (n : Nat) := MvPolynomial (Fin n) R
abbrev SqMatrix (R : Type) [CommRing R] (n : Nat) := Matrix (Fin n) (Fin n) R

def coefficientMatrix {R : Type} [CommRing R] {n : Nat} (W : SqMatrix R n) :
    Matrix (Fin n) (Fin n) (Poly R n) :=
  (MvPolynomial.C : R →+* Poly R n).mapMatrix W

def variableDiagonal {R : Type} [CommRing R] {n : Nat} :
    Matrix (Fin n) (Fin n) (Poly R n) :=
  Matrix.diagonal MvPolynomial.X

def weightedMatrix {R : Type} [CommRing R] {n : Nat} (W : SqMatrix R n) :
    Matrix (Fin n) (Fin n) (Poly R n) :=
  coefficientMatrix W * variableDiagonal * (coefficientMatrix W).transpose

def diagonalLinearForm {R : Type} [CommRing R] {n : Nat}
    (W : SqMatrix R n) (i : Fin n) : Poly R n :=
  ∑ j : Fin n, MvPolynomial.C (W i j ^ 2) * MvPolynomial.X j

end P06WeightedSymmetricDeterminantBridge

def P06_WeightedSymmetricDeterminantBridgeDefinition
    (R : Type) [CommRing R] (n : Nat)
    (W : P06WeightedSymmetricDeterminantBridge.SqMatrix R n) : Prop :=
  (P06WeightedSymmetricDeterminantBridge.weightedMatrix W).det =
      MvPolynomial.C (W.det) ^ 2 * ∏ i : Fin n, MvPolynomial.X i ∧
    ∀ i : Fin n,
      P06WeightedSymmetricDeterminantBridge.weightedMatrix W i i =
        P06WeightedSymmetricDeterminantBridge.diagonalLinearForm W i

end


