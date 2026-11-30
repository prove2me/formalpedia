-- Prove2me | Definitions.hex_15.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialPreservesDiagonalStable
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialPreservesDiagonalStable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T09:38:48.666621+00:00
-- url     : https://prove2.me/theorems/159ce310-9c35-412f-b567-7dafe427d856
-- title:
--   Binomial Preserves Diagonal Stable
-- statement:
--   Definitions and structural lemmas for Binomial Preserves Diagonal Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialPreservesDiagonalStable.lean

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
section
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def negHeightFunctional (ν : Fin n → ℤ) : ℤ := - ∑ c : Fin n, ((c : ℕ) : ℤ) * ν c
end
end Formalism.MainNotions.G.GLWeightTheory


