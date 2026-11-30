-- Prove2me | Definitions.hex_69.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IrreducibleStableContainsEqTop
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_IrreducibleStableContainsEqTop
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:18:40.860699+00:00
-- url     : https://prove2.me/theorems/692d6f9d-bc0c-5e8b-a284-f94563924add
-- title:
--   Irreducible Stable Contains Eq Top
-- statement:
--   Definitions and structural lemmas for Irreducible Stable Contains Eq Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IrreducibleStableContainsEqTop.lean

import Definitions.hex_d1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightLatticeOfFirstPart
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
def loweringOperatorMonoid (E : GLOps n (KK O) V) : Submonoid (Module.End (KK O) V) :=
  Submonoid.closure {g | ∃ a b : Fin n, b < a ∧ g = E a b}
end hw
end Formalism.MainNotions.G.GLWeightTheory


