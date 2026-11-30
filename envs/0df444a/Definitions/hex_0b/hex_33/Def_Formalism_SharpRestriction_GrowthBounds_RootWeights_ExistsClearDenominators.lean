-- Prove2me | Definitions.hex_0b.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsClearDenominators
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsClearDenominators
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:25:00.401639+00:00
-- url     : https://prove2.me/theorems/0b332b6b-edca-53b6-9fd5-bf29c3118ba0
-- title:
--   Exists Clear Denominators
-- statement:
--   Definitions and structural lemmas for Exists Clear Denominators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsClearDenominators.lean

import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_d5.hex_85.Def_Lemmata_GeneralBFactLeftAltForm_MQ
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
section lat
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {W : Type} [AddCommGroup W] [Module (KK O) W] [Module O W] [IsScalarTower O (KK O) W]
def latticeInter (M : Submodule O W) (L : Submodule (KK O) W) : Submodule O L :=
  M.comap (L.subtype.restrictScalars O)
end lat
end Formalism.MainNotions.G.GLWeightTheory


