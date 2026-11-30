-- Prove2me | Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:33:21.197055+00:00
-- url     : https://prove2.me/theorems/5c24689f-74df-5db7-aa5f-28937e6acb79
-- title:
--   Commutator Triple Product Leibniz
-- statement:
--   Definitions and structural lemmas for Commutator Triple Product Leibniz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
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
def ProjectorRecursionProperty (E : GLOps n K V) (c : Fin n) (s : ℕ) (y : V) : Prop :=
  E c c y = -(s : K) • y ∧
    ∀ j, j < c → ∑ i ∈ Iio c, E j i (E i c y) = ((s : K) + (c.val : K)) • E j c y
def extremalProjectorCoeff (K : Type*) [Field K] (m q : ℕ) : K :=
  (-1 : K) ^ q * ((m.factorial : K) / (((q + m).factorial : K) * (q.factorial : K)))
end Formalism.MainNotions.G.GLWeightTheory


