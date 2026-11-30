-- Prove2me | Definitions.hex_f8.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorOfReducibility
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorOfReducibility
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:29:06.022451+00:00
-- url     : https://prove2.me/theorems/f8a9c7c0-bec5-5a05-87b5-caf3968a9fa6
-- title:
--   Extremal Projector Of Reducibility
-- statement:
--   Definitions and structural lemmas for Extremal Projector Of Reducibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorOfReducibility.lean

import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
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
def highestWeightSpace {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V) (mu : Fin n → ℤ) :
    Submodule K V :=
  weightSp E mu ⊓ ⨅ a : Fin n, ⨅ b : Fin n, ⨅ (_ : a < b), LinearMap.ker (E a b)
end Formalism.MainNotions.G.GLWeightTheory


