-- Prove2me | Definitions.hex_05.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThreeLeSplitAt
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThreeLeSplitAt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:37:08.726727+00:00
-- url     : https://prove2.me/theorems/05532784-3f14-5b22-bccf-6bed142d95af
-- title:
--   Three Le Split At
-- statement:
--   Definitions and structural lemmas for Three Le Split At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
namespace GlobalTheory.ShapeUniform
def Big (eps x : ℝ) : Prop := 4 ≤ x ∧ x ^ 6 ≤ Real.exp (x ^ (eps / 3))
variable {eps : ℝ} (Fm : FamP eps) {x : ℝ}
end GlobalTheory.ShapeUniform


