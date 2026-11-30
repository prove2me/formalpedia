-- Prove2me | Definitions.hex_e7.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:33:11.413762+00:00
-- url     : https://prove2.me/theorems/e7712c86-ac0f-5435-8ee5-d77176adcaf0
-- title:
--   Exists Highest Weight Vector Findim
-- statement:
--   Definitions and structural lemmas for Exists Highest Weight Vector Findim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean

import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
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
def raisingFunctional {n : ℕ} (mu : Fin n → ℤ) : ℤ := -∑ c : Fin n, (c.val : ℤ) * mu c
end Formalism.MainNotions.G.GLWeightTheory


