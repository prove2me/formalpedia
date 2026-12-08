-- Prove2me | Definitions.hex_8c.hex_4f.Def_ChanTomoPT_matrixNorms
-- name    : ChanTomoPT_matrixNorms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:56.583295+00:00
-- url     : https://prove2.me/theorems/8c4f9e8d-effd-5ad5-b580-c4a30bfd8283
-- title:
--   Frobenius norm, operator norm and the pseudo-inverse of a Hermitian matrix
-- statement:
--   Matrix norms used in the paper: the Frobenius norm $\|M\|_F=(\sum_{ij}|M_{ij}|^2)^{1/2}$ (Lemmas 5.3, 7.3), the operator norm $\|M\|_{op}$ (largest singular value; Lemma 8.3), and the Moore–Penrose pseudo-inverse $M^{-1}$ of a Hermitian matrix (invert the nonzero eigenvalues; Lemma 7.1, Fact 7.7).
--
--   **Formalization Note** The pseudo-inverse is `cfc (x ↦ x⁻¹)`, which is the Moore–Penrose pseudo-inverse on Hermitian matrices (Lean's `0⁻¹ = 0`); it is applied only to Hermitian matrices.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 7.1, p. 66; Lemma 7.3, p. 66; Lemma 8.3, p. 73

import Mathlib

open Matrix
open scoped MatrixOrder

namespace ChanTomoPT

/-!
# Matrix norms and the pseudo-inverse used in the paper

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2: Frobenius norm (Lemma 7.3, p. 66; Lemma 5.3,
p. 39), operator norm (Lemma 8.3, p. 73), pseudo-inverse (Lemma 7.1, p. 66; Fact 7.7, p. 70).
-/

/-- The Frobenius norm `‖M‖_F = (∑_{i,j} |M_{ij}|²)^{1/2}`. -/
noncomputable def frobNorm {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2)

/-- The operator norm `‖M‖_op` (largest singular value) of `M : ℂ^n → ℂ^m`: the norm of the linear
map `EuclideanSpace ℂ n → EuclideanSpace ℂ m` that `M` represents. -/
noncomputable def opNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- The (Moore–Penrose) pseudo-inverse `M^{-1}` of a Hermitian matrix `M`: invert the nonzero
eigenvalues and keep the zero eigenvalues, written with the continuous functional calculus
`cfc (x ↦ x⁻¹) M` (Lean's `0⁻¹ = 0` is exactly the pseudo-inverse convention).

**Formalization Note.** It is used only on Hermitian (indeed positive semidefinite) matrices, for
which it is the Moore–Penrose pseudo-inverse. On a non-Hermitian argument `cfc` returns `0`;
no statement applies it there. -/
noncomputable def herPinv {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    Matrix n n ℂ :=
  cfc (fun x : ℝ => x⁻¹) M

end ChanTomoPT


