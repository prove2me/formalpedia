-- Prove2me | solution 2 for Submodule.orthogonalProjectionOnto_eq_sum_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:12.76046+00:00
-- url     : https://prove2.me/submissions/a3f4d388-ecd3-46ac-87d9-0186fd9c824f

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
theorem _root_.solution (b : OrthonormalBasis ι 𝕜 U) :
    U.orthogonalProjectionOnto =
      ∑ i : ι, InnerProductSpace.rankOne 𝕜 (b i) (b i : E) :=
  b.orthogonalProjectionOnto_eq_sum_rankOne
end Submodule
