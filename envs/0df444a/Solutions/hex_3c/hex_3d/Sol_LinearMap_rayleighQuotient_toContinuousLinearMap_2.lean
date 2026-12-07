-- Prove2me | solution 2 for LinearMap.rayleighQuotient_toContinuousLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:56.908233+00:00
-- url     : https://prove2.me/submissions/a1492d09-7f1c-4829-9567-527057c82ca8

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
theorem solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (x : E) :
    LinearMap.rayleighQuotient T x = T.toContinuousLinearMap.rayleighQuotient x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
