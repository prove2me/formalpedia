-- Prove2me | solution 1 for GlobalTheory.LastVertexLoc.block_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:50:46.007762+00:00
-- url     : https://prove2.me/submissions/fe548ce7-c682-4c5a-aec7-b39d75c98ff8

import Mathlib
set_option maxHeartbeats 400000

open IsDedekindDomain NumberField MeasureTheory
noncomputable section
open Matrix ValuativeRel

theorem solution {K : Type} [Field K] {n a c : ℕ} (fr : Fin a ⊕ Fin c ≃ Fin n) (B' : GL (Fin n) K) (β : GL (Fin a) K)
    {P : Matrix (Fin n) (Fin a) K} {A : Matrix (Fin n) (Fin c) K} {H : Matrix (Fin n) (Fin n) K} {X : Matrix (Fin a) (Fin a) K}
    (hB : B'.val.submatrix id fr = fromCols (P * β.val) A) (h1 : H * P = P * X) (h2 : H * A = A) :
    (B'⁻¹.val * H * B'.val).submatrix fr fr = (fromBlocks (β⁻¹.val * X * β.val) 0 0 1 : Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin c) K) := by
  have hβ : β.val * β⁻¹.val = 1 := Units.mul_inv β
  have key : H * B'.val.submatrix id fr
      = B'.val.submatrix id fr * (fromBlocks (β⁻¹.val * X * β.val) 0 0 1 : Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin c) K) := by
    rw [hB, mul_fromCols, fromCols_mul_fromBlocks]
    congr 1
    · rw [Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, h1]
      calc P * X * β.val = P * (β.val * β⁻¹.val) * X * β.val := by rw [hβ, Matrix.mul_one]
        _ = P * β.val * (β⁻¹.val * X * β.val) := by simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_zero, zero_add, Matrix.mul_one, h2]
  have e1 : B'⁻¹.val * B'.val.submatrix id fr = (1 : Matrix (Fin n) (Fin n) K).submatrix id fr := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [← Matrix.mul_apply, Units.inv_mul]
    rfl
  have e2 : (B'⁻¹.val * H * B'.val).submatrix fr fr
      = (B'⁻¹.val * (H * B'.val.submatrix id fr)).submatrix fr id := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mul_assoc]
  rw [e2, key, ← Matrix.mul_assoc, e1]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, fr.injective.eq_iff]
