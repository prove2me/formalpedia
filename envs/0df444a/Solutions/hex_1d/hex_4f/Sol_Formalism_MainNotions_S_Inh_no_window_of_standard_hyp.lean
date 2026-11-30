-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.no_window_of_standard_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:46.900203+00:00
-- url     : https://prove2.me/submissions/bb3db8fc-489c-4e2e-8d9c-7946ee70d1c4

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
import Theorems.hex_69.hex_ae.Thm_Formalism_MainNotions_S_Inh_sixteen_le_mul_of_stdOfHyp_of_hyp0
import Theorems.hex_8a.hex_fb.Thm_Formalism_MainNotions_S_standing_hypotheses_hold_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
variable {eps : ℝ}
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (Fm : FamP eps) (C0 Ch Cβ : ℝ) (h1 : 1 ≤ C0) (hR : ResidualStandingConditions Fm) (hs : Cβ * Ch < 16)
    (pStd : PX.StdHypS Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 Ch Cβ) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ¬ Win Fm C0 x i := by
  have h0 := standing_hypotheses_hold_family (Fm := Fm) C0 h1 hR
  unfold StandingHypothesesWithConstants OwnEv at h0
  obtain ⟨x0, hx0⟩ := h0
  have h2 := pStd 0 0
  unfold OwnEv at h2
  obtain ⟨x1, hx1⟩ := h2
  refine ⟨max x0 x1, fun x hx i hw => ?_⟩
  obtain ⟨hD, hS, hc⟩ := hx0 x (le_of_max_le_left hx) i hw
  have hy0 : Cnt.Hyp0 (Fm.D x i) (Fm.L x i) (sC' Fm) (sCl Fm) (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 :=
    ⟨hS, hD, hc⟩
  have h3 := sixteen_le_mul_of_stdOfHyp_of_hyp0 (Fm.D x i) (Fm.L x i) (sC' Fm) (sCl Fm) (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 Ch 0 0 Cβ
    (hx1 x (le_of_max_le_right hx) i) hy0
  linarith
end Formalism.MainNotions.S.Inh
