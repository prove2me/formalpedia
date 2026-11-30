-- Prove2me | solution 1 for CompanionTheory.Lime.T3.disp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:54:49.723452+00:00
-- url     : https://prove2.me/submissions/4e7d207c-8fbf-4034-9aee-6ffc75b22cb0

import Definitions.hex_88.hex_9e.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_IntegrableOfDec
import Definitions.hex_4e.hex_ca.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HasDerivAtCurve
import Theorems.hex_1f.hex_00.Thm_CompanionTheory_Lime_T3_inG_of_curve
import Theorems.hex_16.hex_d8.Thm_CompanionTheory_Lime_T3_hasDerivAt_curve
import Theorems.hex_3a.hex_10.Thm_CompanionTheory_Lime_T3_norm_dS_le
import Theorems.hex_e6.hex_82.Thm_CompanionTheory_Lime_T3_sqrt_hs_mul_near
import Theorems.hex_97.hex_cf.Thm_CompanionTheory_Lime_T3_cay_facts
import Theorems.hex_a2.hex_12.Thm_CompanionTheory_Lime_T3_hs_inv_sub_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_de.hex_60.Thm_Formalism_REAL_determinant_character_mul_inv
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_4a.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_add
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_34.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_dS_eq_actM
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM dS IsSmoothVecU mem_smD_iff isDerivedOn_smE dS_eq_actM)
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}
namespace CompanionTheory.Lime.T3
theorem _root_.solution (hπ : IsURepOn (UJset ε) π) (x : smD ε π) {C : ℝ}
    (hC : ∀ X, hs X ≤ 1 → ‖actM (smE ε π) X x‖ ≤ C) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {g : UJ ε}
    (hg : g ∈ nearSet ε δ) : ‖π (uMat g) x - x‖ ≤ 7 * δ * C := by
  obtain ⟨γ, γ', h0, h1, hG, hd⟩ := cay_facts g.2 hδ0 hδ hg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp [hs]))
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ w : H, HasDerivAt (fun s => π (γ s) (x : H)) w t ∧
      ‖w‖ ≤ 7 * δ * C := by
    intro t ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨u, hu⟩ : γ t ∈ Set.range fun g : UJ ε => uMat g := by
      rw [(isClosedEmbeddingMatrix m ε).2]; exact hG t ht'
    have hu : uMat u = γ t := hu
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), inUJ ε (γ (t + s)) := by
      have : ∀ᶠ s in 𝓝 (0 : ℝ), t + s ∈ Set.Ioo (-1 : ℝ) 2 :=
        (continuous_const.add continuous_id).continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using ht'))
      exact this.mono fun s hs => hG _ hs
    have hmul : ∀ a b : Matrix (Fin m) (Fin m) ℂ, inUJ ε a → inUJ ε b → inUJ ε (a * b) := by
      intro a b ha hb
      unfold inUJ at *
      rw [Matrix.conjTranspose_mul]
      calc bᴴ * aᴴ * Jm ε * (a * b) = bᴴ * (aᴴ * Jm ε * a) * b := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [ha, hb]
    have hinv : uMat u * uMat u⁻¹ = 1 := determinant_character_mul_inv u
    have hinv' : uMat u⁻¹ * uMat u = 1 := by
      have := determinant_character_mul_inv u⁻¹
      rwa [inv_inv] at this
    have d1 : HasDerivAt (fun s => uMat u⁻¹ * γ (t + s)) (uMat u⁻¹ * γ' t) 0 := by
      have a0 : HasDerivAt γ (γ' t) (t + 0) := by rw [add_zero]; exact (hd t ht).1
      open scoped Matrix.Norms.Frobenius in exact (HasDerivAt.comp_const_add t 0 a0).const_mul (uMat u⁻¹)
    have c0 : uMat u⁻¹ * γ (t + 0) = 1 := by rw [add_zero, ← hu, hinv']
    have hev' : ∀ᶠ s in 𝓝 (0 : ℝ), inUJ ε (uMat u⁻¹ * γ (t + s)) := hev.mono fun s hs => hmul _ _ (u⁻¹).2 hs
    have d2 := hasDerivAt_curve hπ x.2 c0 d1 hev'
    have hY := inG_of_curve c0 d1 hev'
    have d3 := ((π (uMat u)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 d2
    have d4 : HasDerivAt (fun s => π (γ (t + s)) (x : H)) (π (uMat u) (dS π (uMat u⁻¹ * γ' t) x)) 0 := by
      refine d3.congr_of_eventuallyEq ?_
      filter_upwards [hev'] with s hs
      have := hπ.1.2 (uMat u) u.2 _ hs
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul] at this
      simp [this]
    have d5 : HasDerivAt (fun s => π (γ s) (x : H)) (π (uMat u) (dS π (uMat u⁻¹ * γ' t) x)) t := by
      have := HasDerivAt.comp_sub_const t t (f := fun s => π (γ (t + s)) (x : H)) (by rw [sub_self]; exact d4)
      simpa using this
    refine ⟨_, d5, ?_⟩
    rw [hπ.2.1 _ u.2, dS_eq_actM (isDerivedOn_smE hπ) hY x]
    refine (norm_dS_le x hC _).trans (mul_le_mul_of_nonneg_right ?_ hC0)
    have a1 : Real.sqrt (hs (uMat u⁻¹ - 1)) ≤ 5 / 4 := by
      rw [hs_inv_sub_one, hu]
      exact (hd t ht).2.1
    have a2 := sqrt_hs_mul_near (M := γ' t) a1
    have a3 := (hd t ht).2.2
    linarith
  choose! w hw using key
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => π (γ s) (x : H)) (f' := w)
    (fun t ht => (hw t ht).1.hasDerivWithinAt) (fun t ht => (hw t (Set.Ico_subset_Icc_self ht)).2)
  simp only [h0, h1] at this
  rwa [hπ.1.1, one_apply_eq_self] at this
end CompanionTheory.Lime.T3
