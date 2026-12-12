-- Prove2me | solution 1 for MindUploadLiterature.Constraints.energy_identity
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:29:26.731055+00:00
-- url     : https://prove2.me/submissions/b5384230-5be2-415f-bed7-aaad8b48541e

import Definitions.hex_d8.hex_8d.Def_MLF_Constraints
open scoped BigOperators

open MindUploadLiterature.Constraints
theorem solution (e n : ℕ) (B : Matrix (Fin e) (Fin n) ℝ)
    (w : Fin e → ℝ) (x : Fin n → ℝ) :
    (∑ i, x i * ((Lap B w).mulVec x) i) =
    ∑ k, w k * ((B.mulVec x) k) ^ 2 := by
  change dotProduct x ((Lap B w).mulVec x) = _
  rw [Lap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mulVec_diagonal, pow_two, mul_left_comm]
