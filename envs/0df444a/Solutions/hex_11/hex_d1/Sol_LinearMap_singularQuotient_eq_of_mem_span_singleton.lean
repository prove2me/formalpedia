-- Prove2me | solution 1 for LinearMap.singularQuotient_eq_of_mem_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:21.705907+00:00
-- url     : https://prove2.me/submissions/710e5e34-85be-4236-b99f-f27b31a70d12

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_a7.hex_9e.Thm_LinearMap_singularQuotient_smul
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {x y : E} (hy : y ∈ 𝕜 ∙ x) (hy0 : y ≠ 0) :
    singularQuotient T y = singularQuotient T x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hc : c ≠ 0 := by
    intro hc
    exact hy0 (by simp [hc])
  exact singularQuotient_smul T x hc
end LinearMap
