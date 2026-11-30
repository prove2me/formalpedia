-- Prove2me | solution 2 for Submodule.starProjection_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:15.641337+00:00
-- url     : https://prove2.me/submissions/093c6c67-346d-48ef-b5bd-686d87d42db2

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_67.hex_27.Thm_Submodule_orthogonalProjectionOnto_apply_eq_sum
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
namespace Submodule
theorem _root_.solution (b : OrthonormalBasis ι 𝕜 U) (x : E) :
    U.starProjection x =
      ∑ i : ι, inner 𝕜 (b i : E) x • (b i : E) := by
  rw [Submodule.starProjection_apply]
  simpa [map_sum] using congrArg Subtype.val (b.orthogonalProjectionOnto_apply_eq_sum x)
end Submodule
