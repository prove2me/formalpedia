-- Prove2me | Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
-- name    : SLT_MatrixInfra_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:02:42.03116+00:00
-- url     : https://prove2.me/theorems/1bfc2267-0032-550d-b80c-e79789e9975f
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean

import Mathlib.Analysis.InnerProductSpace.SingularValues
set_option autoImplicit false
open Module
noncomputable section
namespace Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
noncomputable def singularValues (A : Matrix m n 𝕜) : ℕ →₀ ℝ :=
  A.toEuclideanLin.singularValues
noncomputable def rightSingularVectorBasis (A : Matrix m n 𝕜) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace
noncomputable def leftSingularVector (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    EuclideanSpace 𝕜 m :=
  (((A.singularValues i : ℝ) : 𝕜)⁻¹) • A.toEuclideanLin (A.rightSingularVectorBasis i)
noncomputable def leftSingularMatrix (A : Matrix m n 𝕜) :
    Matrix m (Fin (Fintype.card n)) 𝕜 :=
  (EuclideanSpace.basisFun m 𝕜).toBasis.toMatrix A.leftSingularVector
noncomputable def singularValueDiagonalMatrix (A : Matrix m n 𝕜) :
    Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜 :=
  Matrix.diagonal fun i => ((A.singularValues i : ℝ) : 𝕜)
noncomputable def rightSingularMatrix (A : Matrix m n 𝕜) :
    Matrix n (Fin (Fintype.card n)) 𝕜 :=
  (EuclideanSpace.basisFun n 𝕜).toBasis.toMatrix A.rightSingularVectorBasis
end Matrix
namespace Matrix
namespace IsHermitian
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
noncomputable def eigenvaluesToEuclideanLin : Fin (Fintype.card n) → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace
noncomputable def eigenvectorBasisToEuclideanLin :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
end IsHermitian
end Matrix
namespace Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
end Submodule


