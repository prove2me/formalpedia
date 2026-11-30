-- Prove2me | Definitions.hex_f2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightModuleBounds
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightModuleBounds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:46:39.06138+00:00
-- url     : https://prove2.me/theorems/f235f470-42b0-47b4-8249-2e57223dbfe2
-- title:
--   Highest Weight Module Bounds
-- statement:
--   Definitions and structural lemmas for Highest Weight Module Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HighestWeightModuleBounds.lean

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def cyclicLevelSubmodule (E : GLOps n K V) (v : V) : ℕ → Submodule K V
  | 0 => Submodule.span K {v}
  | k + 1 => cyclicLevelSubmodule E v k ⊔ ⨆ ab : Fin n × Fin n, ⨆ (_ : ab.2 < ab.1), (cyclicLevelSubmodule E v k).map (E ab.1 ab.2)
def dominantWeightSubmodule [NeZero n] (E : GLOps n K V) (mu : Fin n → ℤ) : Submodule K V :=
  ⨆ ν ∈ {ν : Fin n → ℤ | mu (lastIdx n) ≤ ν (lastIdx n) ∧ ν 0 ≤ mu 0}, weightSp E ν
end Formalism.MainNotions.G.GLWeightTheory


