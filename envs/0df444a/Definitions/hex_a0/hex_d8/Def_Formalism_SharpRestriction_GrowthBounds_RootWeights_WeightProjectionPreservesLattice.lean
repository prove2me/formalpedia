-- Prove2me | Definitions.hex_a0.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionPreservesLattice
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionPreservesLattice
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:06.139526+00:00
-- url     : https://prove2.me/theorems/a0d8f0c8-c708-5d6c-9619-53f2efe76878
-- title:
--   Weight Projection Preserves Lattice
-- statement:
--   Definitions and structural lemmas for Weight Projection Preserves Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionPreservesLattice.lean

import Definitions.hex_0b.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsClearDenominators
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
section pw
variable {n : ℕ} {K : Type} [Field K] {L W : Type} [AddCommGroup L] [Module K L] [AddCommGroup W] [Module K W]
end pw
section lat
variable {n : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {W : Type} [AddCommGroup W] [Module (KK O) W] [Module O W] [IsScalarTower O (KK O) W]
end lat
end Formalism.MainNotions.G.GLWeightTheory


