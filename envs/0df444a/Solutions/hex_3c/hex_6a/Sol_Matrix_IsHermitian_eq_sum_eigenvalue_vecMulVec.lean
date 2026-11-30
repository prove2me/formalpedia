-- Prove2me | solution 1 for Matrix.IsHermitian.eq_sum_eigenvalue_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:02.173422+00:00
-- url     : https://prove2.me/submissions/681a0be2-8ff0-483e-973d-e72172b96f26

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_1d.hex_fd.Thm_Matrix_vecMulVec_star_toEuclideanLin_eq_rankOne
import Theorems.hex_5d.hex_f4.Thm_Matrix_IsHermitian_apply_eigenvectorBasisToEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
open Matrix.IsHermitian
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
namespace Matrix.IsHermitian
theorem _root_.solution :
    A =
      ∑ i : Fin (Fintype.card n),
        (hA.eigenvaluesToEuclideanLin i : 𝕜) •
          Matrix.vecMulVec (hA.eigenvectorBasisToEuclideanLin i)
            (star (hA.eigenvectorBasisToEuclideanLin i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  calc
    A.toEuclideanLin x =
        A.toEuclideanLin
          (∑ i : Fin (Fintype.card n),
            hA.eigenvectorBasisToEuclideanLin.repr x i •
              hA.eigenvectorBasisToEuclideanLin i) := by
      rw [hA.eigenvectorBasisToEuclideanLin.sum_repr x]
    _ = ∑ i : Fin (Fintype.card n),
          hA.eigenvectorBasisToEuclideanLin.repr x i •
            A.toEuclideanLin (hA.eigenvectorBasisToEuclideanLin i) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin (Fintype.card n),
          hA.eigenvectorBasisToEuclideanLin.repr x i •
            ((hA.eigenvaluesToEuclideanLin i : 𝕜) •
              hA.eigenvectorBasisToEuclideanLin i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA.apply_eigenvectorBasisToEuclideanLin i]
    _ = ∑ i : Fin (Fintype.card n),
          (((hA.eigenvaluesToEuclideanLin i : ℝ) : 𝕜) •
            InnerProductSpace.rankOne 𝕜
              (hA.eigenvectorBasisToEuclideanLin i) (hA.eigenvectorBasisToEuclideanLin i)) x := by
      simp only [OrthonormalBasis.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change
        inner 𝕜 (hA.eigenvectorBasisToEuclideanLin i) x •
            ((hA.eigenvaluesToEuclideanLin i : 𝕜) • hA.eigenvectorBasisToEuclideanLin i) =
          (hA.eigenvaluesToEuclideanLin i : 𝕜) •
            (inner 𝕜 (hA.eigenvectorBasisToEuclideanLin i) x •
              hA.eigenvectorBasisToEuclideanLin i)
      rw [smul_smul, smul_smul]
      exact congrArg (fun c : 𝕜 ↦ c • hA.eigenvectorBasisToEuclideanLin i) (mul_comm _ _)
    _ =
        (∑ i : Fin (Fintype.card n),
          (hA.eigenvaluesToEuclideanLin i : 𝕜) •
            Matrix.vecMulVec (hA.eigenvectorBasisToEuclideanLin i)
              (star (hA.eigenvectorBasisToEuclideanLin i))).toEuclideanLin x := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.vecMulVec_star_toEuclideanLin_eq_rankOne]
      rfl
end Matrix.IsHermitian
