-- Prove2me | solution 1 for PositivityTheory.ThKR.Im.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:51:11.660185+00:00
-- url     : https://prove2.me/submissions/8186fda5-77ac-441a-a059-e5b8a8d2a046

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.RealWeil PositivityTheory.RL.Up
variable {l : Type} [Fintype l]
variable [DecidableEq l]
namespace PositivityTheory.ThKR
namespace Im
theorem _root_.solution : Im (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) 1 := ⟨fun _ => rfl, fun w f => by rw [one_mulVec]; rfl⟩
end Im
end PositivityTheory.ThKR
