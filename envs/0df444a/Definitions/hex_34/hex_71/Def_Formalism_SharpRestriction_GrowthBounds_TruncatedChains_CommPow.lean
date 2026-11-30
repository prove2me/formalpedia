-- Prove2me | Definitions.hex_34.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CommPow
-- name    : Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CommPow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:46:24.23643+00:00
-- url     : https://prove2.me/theorems/3471dd24-f6f8-5aba-ad28-ab1a9916b7e3
-- title:
--   Comm Pow
-- statement:
--   Definitions and structural lemmas for Comm Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CommPow.lean

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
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
def cA (K : Type*) [Field K] (s k : ℕ) : K :=
  (-1 : K) ^ k / ((Nat.choose (s + k) k : ℕ) : K) * (((k.factorial : K)⁻¹) * ((k.factorial : K)⁻¹))
end
end Formalism.MainNotions.G.ExtremalProjector


