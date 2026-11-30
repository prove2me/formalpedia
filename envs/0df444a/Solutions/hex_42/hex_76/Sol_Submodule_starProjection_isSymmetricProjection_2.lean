-- Prove2me | solution 2 for Submodule.starProjection_isSymmetricProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:10.350153+00:00
-- url     : https://prove2.me/submissions/d82b79ff-e920-4da2-8482-0b9380f9da45

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
namespace Submodule
theorem _root_.solution :
    (U.starProjection : E →ₗ[𝕜] E).IsSymmetricProjection :=
  U.isSymmetricProjection_starProjection
end Submodule
