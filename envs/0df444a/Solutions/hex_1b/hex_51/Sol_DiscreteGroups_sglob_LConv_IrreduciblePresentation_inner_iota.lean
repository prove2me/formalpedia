-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.IrreduciblePresentation.inner_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:37:20.680137+00:00
-- url     : https://prove2.me/submissions/fde4d894-69ed-4d58-b2b2-5079d133542f

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open UniformSpace
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.IrreduciblePresentation
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)
namespace DiscreteGroups.sglob.LConv.IrreduciblePresentation
theorem _root_.solution (x y : M) : ⟪iota B hB x, iota B hB y⟫_ℂ = B x y := by
  rw [iota_apply, iota_apply, Completion.inner_coe]; rfl
end DiscreteGroups.sglob.LConv.IrreduciblePresentation
