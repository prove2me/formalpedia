-- Prove2me | Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:41:14.267086+00:00
-- url     : https://prove2.me/theorems/6f44d219-5715-5de8-ab65-b20f9afa7d45
-- title:
--   Hom Lattice Divided Power Stable
-- statement:
--   Definitions and structural lemmas for Hom Lattice Divided Power Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HomLatticeDividedPowerStable.lean

import Definitions.hex_a0.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionPreservesLattice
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
variable {n : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {W : Type} [AddCommGroup W] [Module (KK O) W] [Module O W] [IsScalarTower O (KK O) W]
end lat
end Formalism.MainNotions.G.GLWeightTheory


