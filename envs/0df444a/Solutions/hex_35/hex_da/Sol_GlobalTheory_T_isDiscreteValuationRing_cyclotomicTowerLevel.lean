-- Prove2me | solution 1 for GlobalTheory.T.isDiscreteValuationRing_cyclotomicTowerLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:50.205056+00:00
-- url     : https://prove2.me/submissions/df4ceb2a-f38b-49c4-a0bd-64af96e88ef3

import Mathlib
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevelStatement
import Theorems.hex_1d.hex_f7.Thm_GlobalTheory_K5_OnDVR_isDVR_On


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n → ∃ _ : IsDomain (On p n), IsDiscreteValuationRing (On p n) ∧ Irreducible (xn p n - 1) := by
  first | exact @GlobalTheory.K5.OnDVR.isDVR_On | exact GlobalTheory.K5.OnDVR.isDVR_On | (intros; apply GlobalTheory.K5.OnDVR.isDVR_On <;> assumption)
end _root_.GlobalTheory.T
