-- Prove2me | Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:08:57.608003+00:00
-- url     : https://prove2.me/theorems/403a321b-eaf9-434f-9c5d-74e0de210a14
-- title:
--   Weight Projection Diagonal Apply Eq Smul
-- statement:
--   Definitions and structural lemmas for Weight Projection Diagonal Apply Eq Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean

import Definitions.hex_64.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport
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
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
end
end Formalism.MainNotions.G.GLWeightTheory


