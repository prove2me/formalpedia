-- Prove2me | Definitions.hex_d1.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MuNcHaar
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MuNcHaar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:33:47.373787+00:00
-- url     : https://prove2.me/theorems/d1f6dee7-4c11-5a8f-a48f-a7c0d735537d
-- title:
--   Mu Nc Haar
-- statement:
--   Definitions and structural lemmas for Mu Nc Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MuNcHaar.lean

import Mathlib
import Definitions.hex_0a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntLoc
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_f6.hex_fc.Thm_Formalism_FourierDecayAlt_P_B2x3_haarG
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_41.hex_62.Thm_Formalism_FourierDecayAlt_P_character_exists_alt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_68.hex_03.Thm_Formalism_L2_SG_Pf_BaseOf_haarG_B
import Theorems.hex_ee.hex_f7.Thm_Formalism_L2_SG_Pf_BaseOf_k_pos
import Theorems.hex_52.hex_9e.Thm_Formalism_L2_SG_Pf_BaseOf_sec_exists
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_b6.hex_9a.Thm_Formalism_L2_SG_Pf_Choice_colsTypeTr_of
import Theorems.hex_28.hex_bf.Thm_Formalism_L2_SG_Pf_Choice_kapN_ne_zero
import Theorems.hex_51.hex_63.Thm_Formalism_L2_SG_Pf_cfS_ne
import Theorems.hex_92.hex_a9.Thm_Formalism_L2_SG_Pf_muT_ne
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_b6.hex_0b.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_zc_eq
import Theorems.hex_33.hex_2d.Thm_Formalism_L2_SG_RealObj_EnergyIntTor_haarN_tor
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958
import Theorems.hex_b2.hex_c9.Thm_P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_transpC__ec58e5e52c54
import Theorems.hex_85.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__lbHaarUp_proved_9710c5be9b7a
import Theorems.hex_b4.hex_05.Thm_P2M_Formalism_MainNotions_BridgeLemma__lbRepOfHC_proved_359b32b90b62
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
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
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
namespace Formalism.L2.SG.RealObj.EnergyIntLoc
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
theorem muNc_haar (hθ : 0 < θ) :
    Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Nset D.R.k D.R.rS) ((muNB D θ).map (conjE (Formalism.L2.SG.Pf.muT_ne D))) :=
  haarN_tor (Formalism.L2.SG.Pf.muT_ne D)
    (Formalism.MainNotions.BridgeCSB.haarLieN _ _ _ (Formalism.L2.SG.Pf.Choice.kapN_ne_zero D hθ) ENNReal.ofReal_ne_top)
theorem hty_c (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    IsHCTypeW D.R.k D.R.rS (zB X (C.Qi τ) u τ) (fun i => ((D.hcW u τ).u i : ℝ)) (piB X (Qcs C τ) (Qics C τ) u τ) := by
  have h := Formalism.L2.SG.Pf.Choice.colsTypeTr_of X (Formalism.L2.SG.Pf.cfS_ne D) (transpC' C τ) u
  rw [zc_eq] at h
  have hp : X.pl (vOf X τ) = τ := by
    first
    | simp [vOf]
    | (unfold vOf; simp)
    | rfl
  rw [hp] at h
  exact h
theorem zT (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    Formalism.QuantumDeterminants.inWb D.R.k D.R.rS (zB X (C.Qi τ) u τ) ∧ 0 < Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by
  refine ⟨(Formalism.L2.SG.Pf.zTr C u τ).1, ?_⟩
  rw [(Formalism.L2.SG.Pf.zTr C u τ).2]
  exact Formalism.L2.SG.Pf.Choice.Tr_pos D u
def Dc (C : Choice X θ) (hθ : 0 < θ) (u u' : D.what₂.Word) (τ : D.what₂.Tau) :
    Formalism.FourierDecayAlt.B.RealPlaceData D.R.k D.R.rS (X.Vloc u (vOf X τ)) (X.Vloc u' (vOf X τ)) where
  z := zB X (C.Qi τ) u τ
  z' := zB X (C.Qi τ) u' τ
  π := piB X (Qcs C τ) (Qics C τ) u τ
  π' := piB X (Qcs C τ) (Qics C τ) u' τ
  μG := muGB X (Qcs C τ) (Qics C τ) τ
  μW := C.muW u τ
  μN := (muNB D θ).map (conjE (Formalism.L2.SG.Pf.muT_ne D))
  μW' := C.muW u' τ
  μsec := (Formalism.L2.SG.Pf.BaseOf.sec_exists (Formalism.L2.SG.Pf.BaseOf.k_pos D) _ _ (zT C u τ).2 (zT C u' τ).2
    (let ⟨g, hg, _⟩ := hty_c C u τ; ⟨g, hg⟩) (let ⟨g, hg, _⟩ := hty_c C u' τ; ⟨g, hg⟩)).choose
  χ := Formalism.FourierDecayAlt.P.character_exists_alt.choose
  k_pos := Formalism.L2.SG.Pf.BaseOf.k_pos D
  z_mem := (zT C u τ).1
  z'_mem := (zT C u' τ).1
  T_pos := (zT C u τ).2
  T'_pos := (zT C u' τ).2
  π_rep := (Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved _ _ _ _ _ _ (zT C u τ).1 (zT C u τ).2 (hty_c C u τ)).1
  π'_rep := (Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved _ _ _ _ _ _ (zT C u' τ).1 (zT C u' τ).2 (hty_c C u' τ)).1
  π_unitary := (Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved _ _ _ _ _ _ (zT C u τ).1 (zT C u τ).2 (hty_c C u τ)).2.1
  π'_unitary := (Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved _ _ _ _ _ _ (zT C u' τ).1 (zT C u' τ).2 (hty_c C u' τ)).2.1
  π_cont := (Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved _ _ _ _ _ _ (zT C u τ).1 (zT C u τ).2 (hty_c C u τ)).2.2
  π'_cont := (Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved _ _ _ _ _ _ (zT C u' τ).1 (zT C u' τ).2 (hty_c C u' τ)).2.2
  haarG := Formalism.L2.SG.Pf.BaseOf.haarG_B (n_eq' X) (X.B.I.ε (vOf X τ)) (transpC' C τ).2.1 (transpC' C τ).2.2.1
  haarW := Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.1 _ _ _ _ (zT C u τ).1 (zT C u τ).2 (C.muW_haar u τ)
  haarN := Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.2 _ _ _ (muNc_haar hθ)
  haarW' := Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.1 _ _ _ _ (zT C u' τ).1 (zT C u' τ).2 (C.muW_haar u' τ)
  sec := (Formalism.L2.SG.Pf.BaseOf.sec_exists (Formalism.L2.SG.Pf.BaseOf.k_pos D) _ _ (zT C u τ).2 (zT C u' τ).2
    (let ⟨g, hg, _⟩ := hty_c C u τ; ⟨g, hg⟩) (let ⟨g, hg, _⟩ := hty_c C u' τ; ⟨g, hg⟩)).choose_spec
  χ_smooth := Formalism.FourierDecayAlt.P.character_exists_alt.choose_spec.1
  χ_supp := Formalism.FourierDecayAlt.P.character_exists_alt.choose_spec.2.1
  χ_int := Formalism.FourierDecayAlt.P.character_exists_alt.choose_spec.2.2
end Formalism.L2.SG.RealObj.EnergyIntLoc


