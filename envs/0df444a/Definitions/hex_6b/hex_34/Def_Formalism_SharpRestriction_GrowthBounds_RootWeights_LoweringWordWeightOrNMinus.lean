-- Prove2me | Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:24:13.015142+00:00
-- url     : https://prove2.me/theorems/6b3493ab-7f3c-5cf2-ba16-f9b3703ddb19
-- title:
--   Lowering Word Weight Or NMinus
-- statement:
--   Definitions and structural lemmas for Lowering Word Weight Or NMinus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def commonKernelOperators (E : GLOps n K V) : Submodule K V := ⨅ a, ⨅ b, LinearMap.ker (E a b)
def loweringWordMonoid (E : GLOps n K V) : Submonoid (Module.End K V) :=
  Submonoid.closure {F | ∃ a b : Fin n, b < a ∧ F = E a b}
def loweringWordSpan (E : GLOps n K V) (v : V) : Submodule K V :=
  Submodule.span K {x | ∃ u ∈ loweringWordMonoid E, x = u v}
end Formalism.MainNotions.G.GLWeightTheory


