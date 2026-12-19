-- Prove2me | solution 1 for P06_WeightedSymmetricDeterminantBridgeResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T13:45:27.674292+00:00
-- url     : https://prove2.me/submissions/a307630d-2e36-4330-93a7-aa96a29332f7

import Definitions.hex_d5.hex_ec.Def_P06_WeightedSymmetricDeterminantBridgeDefinition
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace WeightedSymmetricDeterminantProof

open P06WeightedSymmetricDeterminantBridge

variable {R : Type} [CommRing R]

theorem determinant_factorization {n : Nat} (W : SqMatrix R n) :
    (weightedMatrix W).det =
      MvPolynomial.C (W.det) ^ 2 * ∏ i : Fin n, MvPolynomial.X i := by
  have hdet : (coefficientMatrix W).det = MvPolynomial.C (W.det) := by
    symm
    exact RingHom.map_det (MvPolynomial.C : R →+* Poly R n) W
  unfold weightedMatrix variableDiagonal
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, hdet]
  ring

theorem diagonal_entry {n : Nat} (W : SqMatrix R n) (i : Fin n) :
    weightedMatrix W i i = diagonalLinearForm W i := by
  classical
  have hform : weightedMatrix W i i =
      ∑ j : Fin n,
        (MvPolynomial.C (W i j) * MvPolynomial.X j) * MvPolynomial.C (W i j) := by
    simp [weightedMatrix, variableDiagonal, coefficientMatrix, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply]
  rw [hform]
  unfold diagonalLinearForm
  apply Finset.sum_congr rfl
  intro j hj
  simp [map_pow]
  ring

end WeightedSymmetricDeterminantProof

/-- The determinant factorization and every diagonal-entry identity for
W·diag(X)·Wᵀ, with no nonsingularity or field assumption. -/
theorem solution {R : Type} [CommRing R] {n : Nat}
    (W : P06WeightedSymmetricDeterminantBridge.SqMatrix R n) :
    P06_WeightedSymmetricDeterminantBridgeDefinition R n W := by
  refine ⟨?_, ?_⟩
  · exact WeightedSymmetricDeterminantProof.determinant_factorization W
  · intro i
    exact WeightedSymmetricDeterminantProof.diagonal_entry W i

example {R : Type} [CommRing R] (W : Matrix (Fin 0) (Fin 0) R) :
    P06_WeightedSymmetricDeterminantBridgeDefinition R 0 W :=
  solution W

example {R : Type} [CommRing R] (W : Matrix (Fin 1) (Fin 1) R) :
    P06_WeightedSymmetricDeterminantBridgeDefinition R 1 W :=
  solution W

example {R : Type} [CommRing R] (W : Matrix (Fin 2) (Fin 2) R) :
    P06_WeightedSymmetricDeterminantBridgeDefinition R 2 W :=
  solution W

#print axioms solution
