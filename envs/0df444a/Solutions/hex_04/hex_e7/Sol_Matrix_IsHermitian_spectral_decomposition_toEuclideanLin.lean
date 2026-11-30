-- Prove2me | solution 1 for Matrix.IsHermitian.spectral_decomposition_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:01.296407+00:00
-- url     : https://prove2.me/submissions/536ab12d-e091-440e-8eb9-e21ff5a7663a

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
open Matrix.IsHermitian
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
namespace Matrix.IsHermitian
theorem _root_.solution :
    letI b := hA.eigenvectorBasisToEuclideanLin.toBasis
    A.toEuclideanLin.toMatrix b b =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvaluesToEuclideanLin) := by
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).toMatrix_eigenvectorBasis
    finrank_euclideanSpace
end Matrix.IsHermitian
