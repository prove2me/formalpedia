-- Prove2me | Definitions.hex_16.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionDenominatorBound
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionDenominatorBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:52:03.90148+00:00
-- url     : https://prove2.me/theorems/16202051-6b32-5db7-94f7-1fbf88a8c55a
-- title:
--   Invariant Projection Denominator Bound
-- statement:
--   Definitions and structural lemmas for Invariant Projection Denominator Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionDenominatorBound.lean

import Definitions.hex_e9.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionKillsNonzeroWeight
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
def ExtremalProjectorProperties {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V) (L : ℕ) : Prop :=
  ∀ (c : Fin n) (u : V), u ∈ weightSp E 0 → (∀ a b : Fin n, a < c → b < c → E a b u = 0) →
    (∀ j, j < c → E j c (extremalProjector E c L u) = 0) ∧
    (∀ a b : Fin n, a < c → b < c → E a b (extremalProjector E c L u) = 0) ∧
    extremalProjector E c L u ∈ weightSp E 0 ∧
    ∃ w : Fin n → V, extremalProjector E c L u = u + ∑ i ∈ Finset.Iio c, E c i (w i)
end Formalism.MainNotions.G.GLWeightTheory


