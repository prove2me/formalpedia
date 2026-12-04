-- Prove2me | solution 1 for PositivityTheory.ThKR.Im.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:47:59.268803+00:00
-- url     : https://prove2.me/submissions/f7b24986-e7f4-46d7-874d-379c78cc8859

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution {s s' : Matrix (l ⊕ l) (l ⊕ l) ℝ} {U U' : Sch l →L[ℂ] Sch l} (h : Im s U) (h' : Im s' U') :
    Im (s * s') (U * U') :=
  ⟨fun f => (h.1 _).trans (h'.1 f), fun w f => by
    rw [ContinuousLinearMap.mul_apply, h'.2, h.2, mulVec_mulVec]
    rfl⟩
end Im
end PositivityTheory.ThKR
