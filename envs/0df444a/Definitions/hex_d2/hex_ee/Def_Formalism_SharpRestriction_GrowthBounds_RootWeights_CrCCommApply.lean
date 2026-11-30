-- Prove2me | Definitions.hex_d2.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrCCommApply
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_CrCCommApply
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:13:12.90727+00:00
-- url     : https://prove2.me/theorems/d2eeb813-61db-5b5d-ad1b-ed042b1674e5
-- title:
--   Cr CComm Apply
-- statement:
--   Definitions and structural lemmas for Cr CComm Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrCCommApply.lean

import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
import Definitions.hex_b8.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementB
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
def cr_C (E : GLOps n K V) : Module.End K V := ∑ a : Fin n, ∑ b : Fin n, E a b * E b a
end Formalism.MainNotions.G.GLWeightTheory


