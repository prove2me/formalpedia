-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.half_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:14.887093+00:00
-- url     : https://prove2.me/submissions/3e2f5f1f-5b4a-429f-9397-ced4884f42fd

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_3b.hex_51.Thm_GlobalTheory_Core_RkFamModel_rankCondition_rankOne_iff_eq_zero
import Theorems.hex_df.hex_45.Thm_GlobalTheory_Core_RkFamModel_recd_share
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_10.hex_e7.Thm_GlobalTheory_Core_Rk_FamInh_recd_sameWord
import Theorems.hex_0a.hex_56.Thm_GlobalTheory_Core_Rk_FamInh_recd_share
import Theorems.hex_85.hex_ee.Thm_GlobalTheory_Core_Rk_room_le_and_share_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution (p p' : LvP) {ε : ℝ} (hε : 0 < ε) :
    (fam p (fun _ => 0) 0).RKWeakOver (clsN p' fun _ => 1) ε ∧ ¬ (fam p (fun _ => 0) 0).RKRoomOver (clsN p' fun _ => 1) ε := by
  constructor
  · obtain ⟨C, h⟩ := exists_const (Real.log (xOf p)) (Real.log p'.T) hε.le
    obtain ⟨x₁, hx₁⟩ := room_le_and_share_le hε C
    refine ⟨C, fam_someAt p _ _ (max 1 x₁) fun x hx t => ?_⟩
    obtain ⟨h1, h2⟩ := hx₁ x (le_of_max_le_right hx)
    obtain ⟨h3, h4⟩ := h x (le_of_max_le_left hx)
    refine ⟨recd p' t 0 1 1, (), ⟨t, rfl⟩, (recd_sameWord ..).2 ⟨rfl, rfl⟩, ⟨le_trans (sub_le_sub_left h1 _) h3, h4⟩,
      (recd_share p' t 0 1 () _).2 ?_⟩
    push_cast
    linarith
  · refine Pts.not_rkRoomOver ?_
    rintro x D u ⟨t, rfl⟩ h
    exact absurd ((rankCondition_rankOne_iff_eq_zero p' t 0 1 u).1 h) one_ne_zero
end GlobalTheory.Core.RkOverModel
