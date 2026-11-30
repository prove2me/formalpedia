-- Prove2me | solution 1 for Matrix.adjoint_comp_self_apply_eq_sum_sq_singularValue_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:03.928004+00:00
-- url     : https://prove2.me/submissions/7718d2d8-0d9a-4124-a9f4-1cad00522323

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_96.hex_14.Thm_Matrix_adjoint_comp_self_apply_rightSingularVectorBasis
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) x =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.rightSingularVectorBasis i) (A.rightSingularVectorBasis i)) x := by
  calc
    (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) x =
        (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
          (∑ i : Fin (Fintype.card n),
            A.rightSingularVectorBasis.repr x i • A.rightSingularVectorBasis i) := by
      rw [A.rightSingularVectorBasis.sum_repr x]
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr x i •
            (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
              (A.rightSingularVectorBasis i) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr x i •
            (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
    _ = ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.rightSingularVectorBasis i) (A.rightSingularVectorBasis i)) x := by
      simp only [OrthonormalBasis.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change
        inner 𝕜 (A.rightSingularVectorBasis i) x •
            (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i) =
          ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
            (inner 𝕜 (A.rightSingularVectorBasis i) x • A.rightSingularVectorBasis i)
      rw [smul_smul, smul_smul]
      exact congrArg (fun c : 𝕜 ↦ c • A.rightSingularVectorBasis i) (mul_comm _ _)
end Matrix
