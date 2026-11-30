-- Prove2me | solution 1 for LinearMap.maxRayleighQuotientOn_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:53.183554+00:00
-- url     : https://prove2.me/submissions/0366a9f7-c036-47b7-88ff-c3399e31c6bb

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_7d.hex_d5.Thm_LinearMap_bddAbove_range_rayleighQuotientOn
import Theorems.hex_9f.hex_3d.Thm_LinearMap_rayleighQuotient_eq_of_mem_span_singleton

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {x : E} (hx : x ≠ 0) :
    maxRayleighQuotientOn T (𝕜 ∙ x) = rayleighQuotient T x := by
  haveI : Nonempty { y : (𝕜 ∙ x : Submodule 𝕜 E) // (y : E) ≠ 0 } :=
    ⟨⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩⟩
  unfold maxRayleighQuotientOn
  apply le_antisymm
  · refine ciSup_le fun y => ?_
    exact (rayleighQuotient_eq_of_mem_span_singleton T y.val.property y.property).le
  · exact le_ciSup (bddAbove_range_rayleighQuotientOn T (𝕜 ∙ x))
      ⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩
end LinearMap
