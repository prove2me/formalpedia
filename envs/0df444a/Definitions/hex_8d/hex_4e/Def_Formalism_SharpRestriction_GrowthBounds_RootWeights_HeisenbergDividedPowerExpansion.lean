-- Prove2me | Definitions.hex_8d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:09:29.840054+00:00
-- url     : https://prove2.me/theorems/8d4eda95-bb86-5774-b620-f3a67cedcf72
-- title:
--   Heisenberg Divided Power Expansion
-- statement:
--   Definitions and structural lemmas for Heisenberg Divided Power Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HeisenbergDividedPowerExpansion.lean

import Definitions.hex_fb.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RestAOfHighestVectorIntegrality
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
section Heisenberg₂
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
def dividedPower (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A] (X : A) (k : ℕ) : A := ((k.factorial : K)⁻¹) • X ^ k
end Heisenberg₂
end Formalism.MainNotions.G.GLWeightTheory


