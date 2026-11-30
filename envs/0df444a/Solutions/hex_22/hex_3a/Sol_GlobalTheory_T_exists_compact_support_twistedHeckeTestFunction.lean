-- Prove2me | solution 1 for GlobalTheory.T.exists_compact_support_twistedHeckeTestFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:56.818628+00:00
-- url     : https://prove2.me/submissions/520b44d8-220d-48d9-a00d-d06f61586051

import Mathlib
import Definitions.hex_6c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSupportTwistedHeckeTestFunction
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_54.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSupportTwistedHeckeTestFunctionStatement
import Theorems.hex_56.hex_0e.Thm_GlobalTheory_FinClsLoc_support_subset_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (f : G.GAf → ℂ),
    IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f → ∃ Ω : Set G.GAf, IsCompact Ω ∧ ∀ g, f g ≠ 0 → g ∈ Ω := by
  first | (exact @GlobalTheory.FinClsLoc.support_subset_compact) | (exact GlobalTheory.FinClsLoc.support_subset_compact) | (intros; apply GlobalTheory.FinClsLoc.support_subset_compact  <;> assumption)
end _root_.GlobalTheory.T
