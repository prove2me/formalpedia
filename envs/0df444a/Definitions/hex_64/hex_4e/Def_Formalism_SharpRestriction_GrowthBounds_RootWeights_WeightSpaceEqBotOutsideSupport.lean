-- Prove2me | Definitions.hex_64.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:58:34.98725+00:00
-- url     : https://prove2.me/theorems/644e2bfd-a0f6-5498-b37f-1c25043af605
-- title:
--   Weight Space Eq Bot Outside Support
-- statement:
--   Definitions and structural lemmas for Weight Space Eq Bot Outside Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightSpaceEqBotOutsideSupport.lean

import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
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
section wt
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
open Classical in

def lagrangeWeightFactor (E : GLOps n K V) (mu nu : Fin n → ℤ) : Module.End K V :=
  if h : ∃ a, nu a ≠ mu a then
    (((mu h.choose : K) - (nu h.choose : K))⁻¹) • (E h.choose h.choose - (nu h.choose : K) • (1 : Module.End K V))
  else 1
def lagrangeOperator (E : GLOps n K V) (mu : Fin n → ℤ) : List (Fin n → ℤ) → Module.End K V
  | [] => 1
  | nu :: l => lagrangeWeightFactor E mu nu * lagrangeOperator E mu l
end wt
end Formalism.MainNotions.G.GLWeightTheory


