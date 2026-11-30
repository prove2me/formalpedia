-- Prove2me | Definitions.hex_9f.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RaiseLowerPowCommutatorOnWeight
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_RaiseLowerPowCommutatorOnWeight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:02.744394+00:00
-- url     : https://prove2.me/theorems/9f6f8306-112c-566c-bfb6-c5880e05a289
-- title:
--   Raise Lower Pow Commutator On Weight
-- statement:
--   Definitions and structural lemmas for Raise Lower Pow Commutator On Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean

import Definitions.hex_8d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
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
section hw
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
end hw
end Formalism.MainNotions.G.GLWeightTheory


