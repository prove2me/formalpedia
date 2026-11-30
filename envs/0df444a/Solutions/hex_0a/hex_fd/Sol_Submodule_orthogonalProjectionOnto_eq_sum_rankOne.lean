-- Prove2me | solution 1 for Submodule.orthogonalProjectionOnto_eq_sum_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:11:44.240967+00:00
-- url     : https://prove2.me/submissions/6fb9cb4f-4a6e-48c0-9445-1e6b1322217c

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
theorem _root_.solution (b : OrthonormalBasis ι 𝕜 U) :
    U.orthogonalProjectionOnto =
      ∑ i : ι, InnerProductSpace.rankOne 𝕜 (b i) (b i : E) := by
  exact b.orthogonalProjectionOnto_eq_sum_rankOne

