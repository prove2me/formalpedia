-- Prove2me | solution 1 for NUS.abs_det_le_prod_euclidean_row_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:05:15.498641+00:00
-- url     : https://prove2.me/submissions/8d705513-9b50-44ab-affd-cd32f46bc9a7

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    |A.det| ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin d))‖ := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨by simp⟩
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) := b.toBasis.orientation
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (A i)
  have h := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b v] at h
  have hd : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    rw [show b.toBasis.toMatrix v = Aᵀ by
      ext i j
      simp [b, v, Module.Basis.toMatrix_apply], Matrix.det_transpose]
  rwa [hd] at h
end NUS
