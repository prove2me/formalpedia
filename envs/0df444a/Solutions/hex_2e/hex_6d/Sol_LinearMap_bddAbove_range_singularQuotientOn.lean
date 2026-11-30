-- Prove2me | solution 1 for LinearMap.bddAbove_range_singularQuotientOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:45.618923+00:00
-- url     : https://prove2.me/submissions/f62962b0-c216-4ccc-93af-966af3f95e7a

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_cb.hex_3b.Thm_LinearMap_bddAbove_range_singularQuotient

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) :
    BddAbove (Set.range fun x : { x : U // (x : E) ≠ 0 } => singularQuotient T x) := by
  obtain ⟨C, hC⟩ := bddAbove_range_singularQuotient T
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC ⟨⟨(x : E), x.property⟩, rfl⟩
end LinearMap
