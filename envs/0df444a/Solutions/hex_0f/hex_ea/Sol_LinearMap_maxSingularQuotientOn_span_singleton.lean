-- Prove2me | solution 1 for LinearMap.maxSingularQuotientOn_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:45:03.538297+00:00
-- url     : https://prove2.me/submissions/654a4b69-f752-400c-b31c-1a185b744a62

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_2e.hex_6d.Thm_LinearMap_bddAbove_range_singularQuotientOn
import Theorems.hex_11.hex_d1.Thm_LinearMap_singularQuotient_eq_of_mem_span_singleton

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {x : E} (hx : x ≠ 0) :
    maxSingularQuotientOn T (𝕜 ∙ x) = singularQuotient T x := by
  haveI : Nonempty { y : (𝕜 ∙ x : Submodule 𝕜 E) // (y : E) ≠ 0 } :=
    ⟨⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩⟩
  unfold maxSingularQuotientOn
  apply le_antisymm
  · refine ciSup_le fun y => ?_
    exact (singularQuotient_eq_of_mem_span_singleton T y.val.property y.property).le
  · exact le_ciSup (bddAbove_range_singularQuotientOn T (𝕜 ∙ x))
      ⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩
end LinearMap
