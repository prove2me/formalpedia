-- Prove2me | Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:11:49.505264+00:00
-- url     : https://prove2.me/theorems/2027b42f-615b-5fb0-ac99-fec33ab58481
-- title:
--   Highest Weight Dominant Holds
-- statement:
--   Definitions and structural lemmas for Highest Weight Dominant Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HighestWeightDominantHolds.lean

import Definitions.hex_e1.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalRep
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
attribute [local instance 100] LieRing.ofAssociativeRing
end Formalism.MainNotions.G.GLWeightTheory


