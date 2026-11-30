-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_proof_168ec41cae06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:32.502137+00:00
-- url     : https://prove2.me/submissions/76ecdb91-d9d2-41e5-a1df-5ee2242bf71a

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_e7.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_self_aba04919264c
import Theorems.hex_3d.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_good_9aa9a6c656ed
import Theorems.hex_ca.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_homot_8a18d9051482
import Theorems.hex_f1.hex_34.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_homot_0c74a14695c9
import Theorems.hex_b2.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_deg_rem_fb819ada40c6
import Theorems.hex_46.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_cellD_apply_6977cfe5c365
import Theorems.hex_ff.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_cellD_apply_not_aa57b8b846d3
import Theorems.hex_ac.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_extC_eq_zero_4f058ee39ddb
import Theorems.hex_e7.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_extC_mem_1c01cdd5de99
import Theorems.hex_3f.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_extC_278fec335950
import Theorems.hex_d0.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_homot_mem_9a8351c72d93
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open CellContract
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace CellContract
theorem _root_.solution : CellContract.Statement := by
  intro S _ K _ _ ι _ _ Ω _ _ y G c hc hbot hmono hins q s hs hds
  have hf := supp_extC S hs hbot
  have h0 := dif_extC_eq_zero S hds
  have hfG := extC_mem S hs
  refine ⟨fun J => homot y c (extC (q + 1) s) J.1,
    Submodule.mem_pi.2 fun J _ => homot_mem S hc hins hmono hfG J.1, ?_⟩
  funext I
  by_cases hI : CellMeets y I.1
  · have hpos : ∃ j, (I.1 j).card ≠ 1 := by
      by_contra h
      have h1 : ∀ j, (I.1 j).card = 1 := fun j => by_contra fun hj => h ⟨j, hj⟩
      have h2 := I.2.2
      simp [h1] at h2
    have hgood : Good y I.1 := ⟨I.2.1, hI⟩
    have hsI : extC (q + 1) s I.1 = s I := by
      unfold extC
      rw [dif_pos I.2]
      rfl
    rw [cellD_apply S q _ I hI, ← hsI, ← dif_homot hc hf h0 I.1 hpos, dif_of_good hgood]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
    congr 1
    unfold extC
    split_ifs with hcell
    · rfl
    · symm
      have hbad : ¬ Good y (rem I.1 ⟨k, i⟩) := fun hg => hcell ⟨hg.1, by
        have h1 := deg_rem hi (by simpa [rem_apply_self] using hg.1 k)
        have h2 := I.2.2
        omega⟩
      exact supp_homot _ _ hbad
  · rw [cellD_apply_not S q _ I hI]
    have hm := (Submodule.mem_pi.1 hs) I (Set.mem_univ _)
    rw [hbot I.1 I.2.1 hI] at hm
    exact ((Submodule.mem_bot S).1 hm).symm
end CellContract
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
