-- Prove2me | Definitions.hex_0c.hex_05.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrr
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvIrr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:45:56.521321+00:00
-- url     : https://prove2.me/theorems/0c054376-76e2-52a9-9f31-d8e3ba29dcd5
-- title:
--   LConv Irr
-- statement:
--   Definitions and structural lemmas for LConv Irr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrr.lean

import Definitions.hex_85.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrAvg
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
open UniformSpace GlobalTheory.PRep
namespace DiscreteGroups.sglob.LConv.IrreduciblePresentation
variable {M : Type} [AddCommGroup M] [Module ℂ M] (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)
variable {G : Type} [Group G] (ρ : Representation ℂ G M) (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
end DiscreteGroups.sglob.LConv.IrreduciblePresentation
namespace DiscreteGroups.sglob.LConv
end DiscreteGroups.sglob.LConv


