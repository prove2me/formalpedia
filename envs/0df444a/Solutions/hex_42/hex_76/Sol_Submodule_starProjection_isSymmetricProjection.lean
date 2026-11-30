-- Prove2me | solution 1 for Submodule.starProjection_isSymmetricProjection
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:11:42.382238+00:00
-- url     : https://prove2.me/submissions/9215bdae-5de2-4491-a39c-ef24d83e7041

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
theorem _root_.solution :
    (U.starProjection : E →ₗ[𝕜] E).IsSymmetricProjection := by
  exact Submodule.isSymmetricProjection_starProjection U

