-- Prove2me | solution 1 for Submodule.starProjection_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:20:14.89715+00:00
-- url     : https://prove2.me/submissions/25687d7e-1bac-40cc-b3d1-a79991fad163

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
theorem _root_.solution (b : OrthonormalBasis ι 𝕜 U) (x : E) :
    U.starProjection x =
      ∑ i : ι, inner 𝕜 (b i : E) x • (b i : E) := by
  rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum x]
  simp

