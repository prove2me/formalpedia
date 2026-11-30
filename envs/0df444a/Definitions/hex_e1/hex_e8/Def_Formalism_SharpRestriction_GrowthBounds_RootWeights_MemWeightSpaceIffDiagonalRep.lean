-- Prove2me | Definitions.hex_e1.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalRep
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalRep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:02:46.359832+00:00
-- url     : https://prove2.me/theorems/e1e8a84f-98f1-4941-bef0-eab0f78261e5
-- title:
--   Mem Weight Space Iff Diagonal Rep
-- statement:
--   Definitions and structural lemmas for Mem Weight Space Iff Diagonal Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemWeightSpaceIffDiagonalRep.lean

import Definitions.hex_00.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantIsotypicOrthogonal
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
end Formalism.MainNotions.G.GLWeightTheory


