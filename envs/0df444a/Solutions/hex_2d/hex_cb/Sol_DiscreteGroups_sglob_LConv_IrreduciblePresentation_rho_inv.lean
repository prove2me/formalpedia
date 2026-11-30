-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.IrreduciblePresentation.rho_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:26:24.867133+00:00
-- url     : https://prove2.me/submissions/dcd7df6a-f40d-49c9-86d0-8501e58b0299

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
variable {G : Type} [Group G] (ρ : Representation ℂ G M)
namespace DiscreteGroups.sglob.LConv.IrreduciblePresentation
theorem _root_.solution (g : G) (x : M) : ρ g⁻¹ (ρ g x) = x := by rw [← rho_mul, inv_mul_cancel, rho_one]
end DiscreteGroups.sglob.LConv.IrreduciblePresentation
