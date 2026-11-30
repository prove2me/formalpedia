-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.exists_transversal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:38:40.784896+00:00
-- url     : https://prove2.me/submissions/20ffffe2-8159-435a-9ad9-b0401dfacbb7

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace GlobalTheory.LoopV.Cover
theorem _root_.solution [MeasurableSpace E] [BorelSpace E] (D : Submodule ℤ E)
    (W : Submodule ℝ E) (ε : ℝ) (hε : 0 < ε) (h : ∀ x ∈ D, ∀ w ∈ W, ‖x + w‖ < ε → x ∈ W) :
    ∃ F : Set E, MeasurableSet F ∧ (∀ c ∈ F, ∀ w ∈ W, c + w ∈ F) ∧
      (∀ c, ∃ x ∈ D, c + x ∈ F) ∧ ∀ c ∈ F, ∀ x ∈ D, c + x ∈ F → x ∈ W := by
  obtain ⟨p, hp⟩ := TopologicalSpace.exists_dense_seq E
  let B : ℕ → Set E := fun n => {c | ∃ w ∈ W, ‖c + w - p n‖ < ε / 2}
  let G : ℕ → Set E := fun n => {c | ∃ x ∈ D, c + x ∈ B n}
  have hB : ∀ n, IsOpen (B n) := fun n => by
    have : B n = ⋃ w ∈ W, {c | ‖c + w - p n‖ < ε / 2} := by ext c; simp [B]
    rw [this]
    exact isOpen_biUnion fun w _ => isOpen_lt (by fun_prop) continuous_const
  have hG : ∀ n, IsOpen (G n) := fun n => by
    have : G n = ⋃ x ∈ D, (fun c => c + x) ⁻¹' B n := by ext c; simp [G]
    rw [this]
    exact isOpen_biUnion fun w _ => (hB n).preimage (by fun_prop)
  have hBW : ∀ n c w, w ∈ W → c ∈ B n → c + w ∈ B n := by
    rintro n c w hw ⟨w', hw', h'⟩
    exact ⟨w' - w, W.sub_mem hw' hw, by convert h' using 2; abel⟩
  have hGW : ∀ n c w, w ∈ W → c + w ∈ G n → c ∈ G n := by
    rintro n c w hw ⟨x, hx, h'⟩
    refine ⟨x, hx, ?_⟩
    have := hBW n _ (-w) (W.neg_mem hw) h'
    convert this using 1; abel
  have hGD : ∀ n c x, x ∈ D → c + x ∈ G n → c ∈ G n := by
    rintro n c x hx ⟨y, hy, h'⟩
    exact ⟨x + y, D.add_mem hx hy, by rwa [← add_assoc]⟩
  refine ⟨⋃ n, B n \ ⋃ m < n, G m, ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun n => (hB n).measurableSet.diff
      (isOpen_biUnion fun m _ => hG m).measurableSet
  · intro c hc w hw
    simp only [mem_iUnion, mem_sdiff, not_exists] at hc ⊢
    obtain ⟨n, h1, h2⟩ := hc
    exact ⟨n, hBW n c w hw h1, fun m hm h' => h2 m hm (hGW m c w hw h')⟩
  · intro c
    have hex : ∃ n, c ∈ G n := by
      obtain ⟨n, hn⟩ := hp.exists_dist_lt c (half_pos hε)
      exact ⟨n, 0, D.zero_mem, 0, W.zero_mem, by simpa [dist_eq_norm] using hn⟩
    obtain ⟨x, hx, hb⟩ := Nat.find_spec hex
    refine ⟨x, hx, ?_⟩
    simp only [mem_iUnion, mem_sdiff, not_exists]
    exact ⟨_, hb, fun m hm h' => Nat.find_min hex hm (hGD m c x hx h')⟩
  · intro c hc x hx hcx
    simp only [mem_iUnion, mem_sdiff, not_exists] at hc hcx
    obtain ⟨n, h1, h2⟩ := hc
    obtain ⟨m, h3, h4⟩ := hcx
    have hnm : n = m := by
      rcases lt_trichotomy n m with hl | hl | hl
      · exact absurd ⟨-x, D.neg_mem hx, by simpa using h1⟩ (h4 n hl)
      · exact hl
      · exact absurd ⟨x, hx, h3⟩ (h2 m hl)
    subst hnm
    obtain ⟨w, hw, e1⟩ := h1
    obtain ⟨w', hw', e2⟩ := h3
    refine h x hx (w' - w) (W.sub_mem hw' hw) ?_
    have : x + (w' - w) = (c + x + w' - p n) - (c + w - p n) := by abel
    rw [this]
    have := norm_sub_le (c + x + w' - p n) (c + w - p n)
    linarith
end GlobalTheory.LoopV.Cover
