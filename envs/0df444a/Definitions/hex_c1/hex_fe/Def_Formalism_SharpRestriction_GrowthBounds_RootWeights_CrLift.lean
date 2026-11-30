-- Prove2me | Definitions.hex_c1.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrLift
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_CrLift
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:00:55.891245+00:00
-- url     : https://prove2.me/theorems/c1fe1a50-eb98-4a13-80f4-17b0a29a3ea9
-- title:
--   Cr Lift
-- statement:
--   Definitions and structural lemmas for Cr Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrLift.lean

import Definitions.hex_a5.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirIsotypicNoHigherWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end Formalism.MainNotions.G.GLWeightTheory


