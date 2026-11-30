-- Prove2me | Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:29.384077+00:00
-- url     : https://prove2.me/theorems/adde7003-0d75-50fd-bfcc-5c08505da97c
-- title:
--   Weight Components Mem Invariant
-- statement:
--   Definitions and structural lemmas for Weight Components Mem Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightComponentsMemInvariant.lean

import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_84.hex_0f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightComponentsMemInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (E : GLOps n K V) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W)
end Formalism.MainNotions.G.GLWeightTheory


