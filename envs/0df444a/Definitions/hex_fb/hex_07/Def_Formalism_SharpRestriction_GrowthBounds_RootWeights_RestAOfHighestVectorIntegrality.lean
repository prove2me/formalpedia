-- Prove2me | Definitions.hex_fb.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RestAOfHighestVectorIntegrality
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_RestAOfHighestVectorIntegrality
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:27.450635+00:00
-- url     : https://prove2.me/theorems/fb074aa6-c21b-457c-b3df-52f47ca74bb1
-- title:
--   Rest AOf Highest Vector Integrality
-- statement:
--   Definitions and structural lemmas for Rest AOf Highest Vector Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RestAOfHighestVectorIntegrality.lean

import Definitions.hex_13.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsScalarMultipleMemDelta
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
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
def HighestWeightVectorIntegrality : Prop :=
  ∀ (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (_S : UniformizedDVR p O),
    AdmissibleDVR p n' O →
    ∀ (n : ℕ) [NeZero n] (lam : Fin n → ℤ) (V : Type) [AddCommGroup V] [Module (KK O) V] [Module O V]
      [IsScalarTower O (KK O) V] (E : GLOps n (KK O) V) (v : V), IsIrrHW E lam v →
      v ∈ Nabla (O := O) E lam v
end Formalism.MainNotions.G.GLWeightTheory


