-- Prove2me | solution 1 for GlobalTheory.T.twistedHeckeTestFunction_support_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:13.66578+00:00
-- url     : https://prove2.me/submissions/a67099f0-cf0e-47e2-a197-aef229c95cbb

import Mathlib
import Definitions.hex_3a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHeckeTestFunctionSupportCompact
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_1c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHeckeTestFunctionSupportCompactStatement
import Theorems.hex_4a.hex_41.Thm_GlobalTheory_isTest_support_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (f : G.GAf → ℂ), IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f → ∃ Ω : Set G.GAf, IsCompact Ω ∧ ∀ g, f g ≠ 0 → g ∈ Ω := by
  first | (exact @GlobalTheory.isTest_support_compact) | (exact GlobalTheory.isTest_support_compact) | (intros; apply GlobalTheory.isTest_support_compact  <;> assumption)
end _root_.GlobalTheory.T
