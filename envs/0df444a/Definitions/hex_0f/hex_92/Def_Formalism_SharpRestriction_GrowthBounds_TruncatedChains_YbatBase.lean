-- Prove2me | Definitions.hex_0f.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_YbatBase
-- name    : Formalism_SharpRestriction_GrowthBounds_TruncatedChains_YbatBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:58:18.884999+00:00
-- url     : https://prove2.me/theorems/0f92ee7b-39f8-54ec-9dc3-93ba51bfc01b
-- title:
--   Ybat Base
-- statement:
--   Definitions and structural lemmas for Ybat Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/YbatBase.lean

import Definitions.hex_51.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPairOf
import Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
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
namespace Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
section
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def resOps {m : ℕ} (E : GLOps n K V) (φ : Fin m → Fin n) : GLOps m K V := fun i j => E (φ i) (φ j)
end
end Formalism.MainNotions.G.ExtremalProjector


