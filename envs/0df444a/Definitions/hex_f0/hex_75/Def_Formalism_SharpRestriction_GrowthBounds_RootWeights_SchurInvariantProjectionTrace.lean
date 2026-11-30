-- Prove2me | Definitions.hex_f0.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SchurInvariantProjectionTrace
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_SchurInvariantProjectionTrace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:33.585444+00:00
-- url     : https://prove2.me/theorems/f07539d0-77cf-5197-8a8e-d651953f7255
-- title:
--   Schur Invariant Projection Trace
-- statement:
--   Definitions and structural lemmas for Schur Invariant Projection Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SchurInvariantProjectionTrace.lean

import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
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
def trivialRepresentation (n : ℕ) (K : Type) [Field K] : GLOps n K K := fun _ _ => 0
end Formalism.MainNotions.G.GLWeightTheory


