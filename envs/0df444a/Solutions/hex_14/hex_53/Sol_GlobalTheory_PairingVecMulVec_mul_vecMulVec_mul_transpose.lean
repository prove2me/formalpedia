-- Prove2me | solution 1 for GlobalTheory.PairingVecMulVec.mul_vecMulVec_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:47.4053+00:00
-- url     : https://prove2.me/submissions/7b27cc4a-68cc-410f-9943-cd84003bc6d1

import Mathlib

open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology
noncomputable section

theorem solution {K : Type} [CommRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (B : Matrix (Fin n) (Fin n) K) (p : Fin m → K) (w : Fin n → K) :
    A * Matrix.vecMulVec p w * Bᵀ = Matrix.vecMulVec (A *ᵥ p) (B *ᵥ w) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

