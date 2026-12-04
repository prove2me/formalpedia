-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.scalarAgreeC_of_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:17:22.490497+00:00
-- url     : https://prove2.me/submissions/7543b25a-777a-4937-8be0-376c5a9cf952

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Theorems.hex_5e.hex_a2.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_ker_map_le_span
import Theorems.hex_fd.hex_49.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_hJ_add_right
import Theorems.hex_9f.hex_eb.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_hJ_smul_right
import Theorems.hex_48.hex_62.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_hJ_zero_right
import Theorems.hex_f3.hex_d4.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_add
import Theorems.hex_f6.hex_2b.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_smul
import Theorems.hex_60.hex_ba.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_frm_one
import Theorems.hex_af.hex_92.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_eq_of_perp
import Theorems.hex_a4.hex_fd.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_firstNormal_rational
import Theorems.hex_91.hex_ea.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_secondNormal_rational
import Theorems.hex_f7.hex_f5.Thm_Formalism_L2_SG_Pf_RowForm_uMat_ratM
import Theorems.hex_5b.hex_76.Thm_Formalism_L2_SG_Pf_RowForm_uMat_inv_ratM
import Theorems.hex_f1.hex_73.Thm_Formalism_L2_SG_Pf_RowForm_classFrameOO2_hE_expand
import Theorems.hex_da.hex_7c.Thm_Formalism_L2_SG_Pf_RowForm_classFrameOO2_hJ_expand
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (κ : TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hR : ScalarAgreeRatC X Y u u' κ) : ScalarAgreeC X Y u u' κ := by
  intro R ρ s₁ s₂ h₁ h₂ v
  obtain ⟨ha, hb, hc⟩ := hR R ρ s₁ s₂ h₁ h₂
  have hPu : IsUnit (X.B.I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (X.B.I.P_unit v)
  rw [uMat_ratM X Y u u' s₁.1 v, uMat_ratM X Y u u' s₂.1 v, uMat_inv_ratM X Y u u' s₁.1 v, uMat_inv_ratM X Y u u' s₂.1 v]
  refine ⟨?_, ?_, ?_⟩
  · rw [firstNormal_rational, firstNormal_rational]
    exact wCoord_eq_of_perp X u v _ _ ha
  · rw [secondNormal_rational, secondNormal_rational]
    exact wCoord_eq_of_perp X u' v _ _ hb
  · intro y₂ hy₂a hy₂b
    set M₁ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E :=
      ((ratM X Y u u' s₁.1 : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) with hM₁
    set M₂ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E :=
      ((ratM X Y u u' s₂.1 : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) with hM₂
    set Mi₁ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E :=
      (((ratM X Y u u' s₁.1)⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) with hMi₁
    set Mi₂ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E :=
      (((ratM X Y u u' s₂.1)⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) with hMi₂
    let wv : Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1) → Fin X.B.I.n → X.B.I.E :=
      Sum.elim (famE X u) (fun b => M₂ *ᵥ famE X u' b)
    let A : Matrix (Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1)) (Fin X.B.I.n) X.B.I.E :=
      fun i j => Formalism.L2.SG.Pf.Level.hE X (wv i) (Pi.single j 1)
    have hA : ∀ x i, (A *ᵥ x) i = Formalism.L2.SG.Pf.Level.hE X (wv i) x := by
      intro x i
      rw [classFrameOO2_hE_expand X (wv i) x]
      rfl
    have hAc : (A.map (X.B.I.φ v)) *ᵥ (X.B.I.P v *ᵥ y₂) = 0 := by
      funext i
      have h0 : hJ (X.B.I.ε v) (rv X.B.I v (wv i)) y₂ = 0 := by
        rcases i with a | b
        · have := hy₂a a
          rw [frm_one] at this
          exact this
        · have := hy₂b b
          rw [frm_one, Formalism.L2.SG.Pf.Level.rv_mulVec] at this
          exact this
      rw [classFrameOO2_hJ_expand] at h0
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using h0
    have hspan := ClassFrameOO2Aux.ker_map_le_span (X.B.I.φ v) A _ hAc
    have key : ∀ z ∈ Submodule.span ℂ ((fun x : Fin X.B.I.n → X.B.I.E => X.B.I.φ v ∘ x) '' {x | A *ᵥ x = 0}),
        ∃ y₁ : Fin X.B.I.n → ℂ,
          (∀ a, hJ (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v a) y₁ = 0) ∧
          (∀ b, hJ (X.B.I.ε v) (rl X v M₁ *ᵥ Formalism.L2.SG.RealObj.frm X u' 1 v b) y₁ = 0) ∧
          Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u v) y₁ =
            Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u v) ((X.B.I.P v)⁻¹ *ᵥ z) ∧
          Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u' v) (rl X v Mi₁ *ᵥ y₁) =
            Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u' v) (rl X v Mi₂ *ᵥ ((X.B.I.P v)⁻¹ *ᵥ z)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x, hx, rfl⟩ := hz
        have hx0 : A *ᵥ x = 0 := hx
        have hxU : orthogonalComplementRational X u u' M₂ x := by
          refine ⟨fun a => ?_, fun b => ?_⟩
          · have := congrFun hx0 (Sum.inl a)
            rw [hA] at this
            exact this
          · have := congrFun hx0 (Sum.inr b)
            rw [hA] at this
            exact this
        obtain ⟨x₁, hx₁, hd1, hd2⟩ := hc x hxU
        have hrv : (X.B.I.P v)⁻¹ *ᵥ (X.B.I.φ v ∘ x) = rv X.B.I v x := rfl
        refine ⟨rv X.B.I v x₁, fun a => ?_, fun b => ?_, ?_, ?_⟩
        · rw [frm_one, Formalism.L2.SG.Pf.Level.hJ_rv, hx₁.1 a, map_zero]
        · rw [frm_one, Formalism.L2.SG.Pf.Level.rv_mulVec, Formalism.L2.SG.Pf.Level.hJ_rv, hx₁.2 b, map_zero]
        · rw [hrv]
          exact wCoord_eq_of_perp X u v _ _ hd1
        · rw [hrv, Formalism.L2.SG.Pf.Level.rv_mulVec, Formalism.L2.SG.Pf.Level.rv_mulVec]
          exact wCoord_eq_of_perp X u' v _ _ hd2
      | zero =>
        refine ⟨0, fun a => hJ_zero_right _ _, fun b => hJ_zero_right _ _, ?_, ?_⟩
        · rw [Matrix.mulVec_zero]
        · rw [Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
      | add z z' _ _ hz hz' =>
        obtain ⟨y, ya, yb, yc, yd⟩ := hz
        obtain ⟨y', ya', yb', yc', yd'⟩ := hz'
        refine ⟨y + y', fun a => ?_, fun b => ?_, ?_, ?_⟩
        · rw [hJ_add_right, ya a, ya' a, add_zero]
        · rw [hJ_add_right, yb b, yb' b, add_zero]
        · rw [Matrix.mulVec_add, wCoord_add, wCoord_add, yc, yc']
        · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, wCoord_add, wCoord_add, yd, yd']
      | smul c z _ hz =>
        obtain ⟨y, ya, yb, yc, yd⟩ := hz
        refine ⟨c • y, fun a => ?_, fun b => ?_, ?_, ?_⟩
        · rw [hJ_smul_right, ya a, mul_zero]
        · rw [hJ_smul_right, yb b, mul_zero]
        · rw [Matrix.mulVec_smul, wCoord_smul, wCoord_smul, yc]
        · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, wCoord_smul, wCoord_smul, yd]
    have hy2 : (X.B.I.P v)⁻¹ *ᵥ (X.B.I.P v *ᵥ y₂) = y₂ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPu, Matrix.one_mulVec]
    obtain ⟨y₁, k1, k2, k3, k4⟩ := key _ hspan
    rw [hy2] at k3 k4
    exact ⟨y₁, k1, k2, k3, k4⟩
end Formalism.L2.SG.Pf.RowForm
