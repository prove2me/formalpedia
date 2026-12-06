-- Prove2me | solution 1 for ssc_canonical_rank
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:23.85068+00:00
-- url     : https://prove2.me/submissions/67fce427-49ac-4c57-b215-43090651121c

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod


theorem solution {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) (K : Finset (Fin r))
    (first : ∀ i ∈ K, ∃ j, M i j = 1 ∧ ∀ h < i, M h j = 0) : K.card ≤ M.rank := by
  classical
  have witness (i : K) := first i.val i.property
  choose j diagonal above using witness
  let B : Matrix K K (ZMod 2) := M.submatrix (fun i : K => i.val) j
  have tri : B.IsLowerTriangular := by
    intro i k hik
    exact above k i.val hik
  have hdiag (i : K) : B i i = 1 := diagonal i
  have hdet : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular B tri]
    simp [hdiag]
  have full := Matrix.rank_of_det_ne_zero (hdet ▸ (one_ne_zero : (1 : ZMod 2) ≠ 0))
  have upper : B.rank ≤ M.rank := M.rank_submatrix_le _ _
  simpa [full] using upper
