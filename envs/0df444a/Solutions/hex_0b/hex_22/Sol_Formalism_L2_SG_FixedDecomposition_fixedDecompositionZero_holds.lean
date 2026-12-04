-- Prove2me | solution 1 for Formalism.L2.SG.FixedDecomposition.fixedDecompositionZero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:21:23.961594+00:00
-- url     : https://prove2.me/submissions/2848d30e-824d-4588-9283-de82133354a8

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_a0.hex_0a.Thm_Formalism_L2_SG_FixedDecomposition_Phi_zpow_mem
import Theorems.hex_2a.hex_d4.Thm_Formalism_L2_SG_FixedDecomposition_isCompact_range_Phi
import Theorems.hex_6b.hex_6d.Thm_Formalism_L2_SG_FixedDecomposition_hJ_Xs_w
import Theorems.hex_21.hex_52.Thm_Formalism_L2_SG_FixedDecomposition_Xs_iso
import Theorems.hex_19.hex_42.Thm_Formalism_L2_SG_FixedDecomposition_Xs_le_E
import Theorems.hex_19.hex_c4.Thm_Formalism_L2_SG_FixedDecomposition_span_le_span_fixedSubspace
import Theorems.hex_00.hex_cb.Thm_Formalism_L2_SG_FixedDecomposition_exists_wt
import Theorems.hex_fe.hex_d3.Thm_Formalism_L2_SG_FixedDecomposition_rad
import Theorems.hex_65.hex_cb.Thm_Formalism_L2_SG_FixedDecomposition_Xp_span
import Theorems.hex_3c.hex_69.Thm_Formalism_L2_SG_FixedDecomposition_hJ_sum_sum
import Theorems.hex_e8.hex_8b.Thm_Formalism_L2_SG_FixedDecomposition_smat_wt
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e5.hex_b2.Thm_Formalism_HermitianLatticeCounting_P_S4aux_orth_span
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_82.hex_53.Thm_Formalism_L2_SG_CovariantRepresentation_basis_mem_fixedSubspace
import Theorems.hex_a4.hex_2c.Thm_Formalism_L2_SG_CovariantRepresentation_fixNormC
import Theorems.hex_9b.hex_fb.Thm_Formalism_L2_SG_CovariantRepresentation_fix_rv
import Theorems.hex_bc.hex_6c.Thm_Formalism_L2_SG_CovariantRepresentation_ge_mem_fixedSubspace
import Theorems.hex_d0.hex_73.Thm_Formalism_L2_SG_CovariantRepresentation_gz_mem_fixedSubspace
import Theorems.hex_5b.hex_9c.Thm_Formalism_L2_SG_CovariantRepresentation_hJ_unitary
import Theorems.hex_f1.hex_43.Thm_Formalism_L2_SG_CovariantRepresentation_rv_ratLink
import Theorems.hex_dd.hex_32.Thm_Formalism_L2_SG_CovariantRepresentation_zu_mem_fixedSubspaceOfRepresentative
import Theorems.hex_25.hex_e0.Thm_Formalism_L2_SG_KappaOffDiagonal_relRepC
import Theorems.hex_b2.hex_85.Thm_Formalism_L2_SG_Pf_Level_image_lt_r
import Theorems.hex_29.hex_ab.Thm_Formalism_L2_SG_Pf_UkEmb_smat_fix
import Theorems.hex_50.hex_52.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sub_left
import Theorems.hex_28.hex_77.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sub_right
import Theorems.hex_24.hex_e5.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sum_sum
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_7c.Thm_Formalism_MainNotions_S_GramWordSpace_IsRadQQd_rad
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_29.hex_bc.Thm_P2M_PI_SchurPlaces_Geo_spanAt_orth__da845f17489d
import Theorems.hex_bf.hex_13.Thm_P2M_PI_SchurPlaces_Geo_uMat_inv_mul___0c37ce14f56f
import Theorems.hex_95.hex_c3.Thm_PI_SchurPlaces_Geo_hJ_add_left
import Theorems.hex_2d.hex_40.Thm_PI_SchurPlaces_Geo_hJ_add_right
import Theorems.hex_fc.hex_89.Thm_PI_SchurPlaces_Geo_hJ_smul_left
import Theorems.hex_f0.hex_f1.Thm_PI_SchurPlaces_Geo_hJ_smul_right
import Theorems.hex_b5.hex_87.Thm_PI_SchurPlaces_Geo_hJ_sub_left
import Theorems.hex_85.hex_ca.Thm_PI_SchurPlaces_Geo_hJ_sub_right
import Theorems.hex_1f.hex_27.Thm_PI_SchurPlaces_Geo_hJ_sum_left
import Theorems.hex_f9.hex_f4.Thm_PI_SchurPlaces_Geo_hJ_sum_right
import Theorems.hex_1b.hex_ce.Thm_PI_SchurPlaces_Geo_hJ_symm
import Theorems.hex_13.hex_4d.Thm_PI_SchurPlaces_Geo_hJ_unitary
import Theorems.hex_40.hex_51.Thm_PI_SchurPlaces_Geo_orth_span
import Theorems.hex_8b.hex_01.Thm_PI_SchurPlaces_Geo_rvc_add
import Theorems.hex_23.hex_09.Thm_PI_SchurPlaces_Geo_rvc_smul
import Theorems.hex_be.hex_a4.Thm_PI_SchurPlaces_Geo_rvc_zero
import Theorems.hex_0a.hex_85.Thm_PI_SchurPlaces_Geo_spanAt_mono
import Theorems.hex_58.hex_64.Thm_PI_SchurPlaces_Geo_spanAt_orth
import Theorems.hex_68.hex_ea.Thm_PI_SchurPlaces_Geo_uMat_unit
import Theorems.hex_ab.hex_b0.Thm_PI_SchurPlaces_LeviLA_hJ_add_left
import Theorems.hex_7e.hex_b3.Thm_PI_SchurPlaces_LeviLA_hJ_add_right
import Theorems.hex_34.hex_97.Thm_PI_SchurPlaces_LeviLA_hJ_smul_left
import Theorems.hex_33.hex_a0.Thm_PI_SchurPlaces_LeviLA_hJ_smul_right
import Theorems.hex_d5.hex_68.Thm_PI_SchurPlaces_LeviLA_hJ_sum_left
import Theorems.hex_da.hex_ff.Thm_PI_SchurPlaces_LeviLA_hJ_sum_right
import Theorems.hex_39.hex_f0.Thm_PI_SchurPlaces_cplxNF
import Theorems.hex_9e.hex_71.Thm_PI_SchurPlaces_spanAt_mono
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
attribute [local simp] Formalism.L2.S.locC_Fp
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
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}
  (q : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ')
namespace Formalism.L2.SG.FixedDecomposition
theorem _root_.solution : FixedDecompositionZero := by
  intro D X Y u u' t hr hG h hh
  obtain ⟨hrel, hG0⟩ := relRepC D X Y u u' t hr hG
  have hN := fun v => cplxNF D X u u' t.lam t.lam' t.rep hrel hG0 v
  choose wt hwt hwo hon using fun v => exists_wt X t.rep v (hN v).1
  set q := t.rep with hq
  have hIX : ∀ v, spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl) ≤ spanAt X v (lf D (X.Fu u)).fl.X :=
    fun v => Geo.spanAt_mono X v inf_le_left
  have hIX' : ∀ v, spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl) ≤ spanAt X v (frq X q).fl.X :=
    fun v => Geo.spanAt_mono X v inf_le_right
  have hIV : ∀ v, spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl) ≤ spanAt X v (fixedSubspaceOfRepresentative X q) :=
    fun v => (hIX v).trans (span_le_span_fixedSubspace X q v)
  have hIiso : ∀ v, ∀ i ∈ spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl),
      ∀ i' ∈ spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl), hJ (X.B.I.ε v) i i' = 0 :=
    fun v i hi i' hi' => Xs_iso X v i (hIX v hi) i' (hIX v hi')
  have hwtV : ∀ v b, ∀ y ∈ spanAt X v (fixedSubspaceOfRepresentative X q), hJ (X.B.I.ε v) (wt v b) y = 0 :=
    fun v b => spanAt_orth' X v _ _ (hwo v b)
  have hVwt : ∀ v b, ∀ y ∈ spanAt X v (fixedSubspaceOfRepresentative X q), hJ (X.B.I.ε v) y (wt v b) = 0 :=
    fun v b => spanAt_orth X v _ _ (hwo v b)

  have hHp : ∀ v, ∀ p ∈ fixedSubspaceOfRepresentative X q, uMat (h v) *ᵥ rvc X v p = rvc X v p :=
    fun v p hp => Formalism.L2.SG.CovariantRepresentation.fix_rv hh hp v
  have hHu : ∀ v x y, hJ (X.B.I.ε v) (uMat (h v) *ᵥ x) (uMat (h v) *ᵥ y) = hJ (X.B.I.ε v) x y :=
    fun v => hJ_unitary _ (uMat_unit _)

  set G : ∀ v, Matrix (Fin D.R.k) (Fin D.R.k) ℂ :=
    fun v => Matrix.of fun a b => hJ (X.B.I.ε v) (wt v a) (uMat (h v) *ᵥ wt v b) with hGdef
  set r : ∀ v, Fin D.R.k → Fin X.B.I.n → ℂ :=
    fun v b => uMat (h v) *ᵥ wt v b - ∑ a, G v a b • wt v a with hrdef
  have hHwt : ∀ v b, uMat (h v) *ᵥ wt v b = ∑ a, G v a b • wt v a + r v b := fun v b => by
    have e : r v b = uMat (h v) *ᵥ wt v b - ∑ a, G v a b • wt v a := rfl
    rw [e, add_sub_cancel]
  have hrI : ∀ v b, r v b ∈ spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl) := fun v b =>
    rad (hwt v) (hwo v) (hon v) (hN v).2.2 _ (fun p hp => by rw [← hHp v p hp, hHu]; exact hwo v b p hp)
  have Gu : ∀ v, (G v)ᴴ * G v = 1 := by
    intro v
    ext a b
    have h1 := hHu v (wt v a) (wt v b)
    rw [hon, hHwt, hHwt, hJ_add_left, hJ_add_right, hJ_add_right, hJ_sum_sum _ _ (hon v),
      hIiso v _ (hrI v a) _ (hrI v b), hJ_sum_left, hJ_sum_right] at h1
    have hz1 : ∀ c, hJ (X.B.I.ε v) (G v c a • wt v c) (r v b) = 0 := fun c => by
      rw [hJ_smul_left, hwtV v c _ (hIV v (hrI v b)), mul_zero]
    have hz2 : ∀ d, hJ (X.B.I.ε v) (r v a) (G v d b • wt v d) = 0 := fun d => by
      rw [hJ_smul_right, hVwt v d _ (hIV v (hrI v a)), mul_zero]
    simp only [hz1, hz2, Finset.sum_const_zero, add_zero] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    rw [← h1]

  set k : X.B.I.Ginf := Phi (fun v => X.B.I.ε v) wt hon ⟨G, Gu⟩ with hkdef
  have hkm : ∀ v, uMat (k v) = smat (Formalism.REAL.Jm (X.B.I.ε v)) (wt v) (G v) := fun v => rfl
  have hkfix : ∀ v y, (∀ c, hJ (X.B.I.ε v) (wt v c) y = 0) → uMat (k v) *ᵥ y = y := fun v y hy => by
    rw [hkm]; exact smat_fix _ _ (hon v) _ _ hy
  have hkwt : ∀ v b, uMat (k v) *ᵥ wt v b = ∑ c, G v c b • wt v c := fun v b => by
    rw [hkm]; exact smat_wt _ _ (hon v) _ b
  have hkFix : k ∈ pointwiseStabilizerInfinite X q := by
    rintro v _ ⟨p, hp, rfl⟩
    exact hkfix v _ (fun c => by rw [hJ_symm, hwo v c p hp, star_zero])

  set n : X.B.I.Ginf := k⁻¹ * h with hndef
  have hnm : ∀ v, uMat (n v) = uMat ((k v)⁻¹) * uMat (h v) := fun v => rfl
  have hkinv : ∀ v y z, uMat (k v) *ᵥ y = z → uMat ((k v)⁻¹) *ᵥ z = y := fun v y z e => by
    rw [← e, mulVec_mulVec, uMat_inv_mul'', one_mulVec]
  have hnp : ∀ v, ∀ p ∈ fixedSubspaceOfRepresentative X q, uMat (n v) *ᵥ rvc X v p = rvc X v p := fun v p hp => by
    rw [hnm, ← mulVec_mulVec, hHp v p hp]
    exact hkinv v _ _ (hkfix v _ (fun c => by rw [hJ_symm, hwo v c p hp, star_zero]))
  have hnV : ∀ v, ∀ y ∈ spanAt X v (fixedSubspaceOfRepresentative X q), uMat (n v) *ᵥ y = y := fun v y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨p, hp, rfl⟩ := hx; exact hnp v p hp
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add, hx, hy]
    | smul c x _ hx => rw [mulVec_smul, hx]
  have hnwt : ∀ v b, uMat (n v) *ᵥ wt v b = wt v b + r v b := fun v b => by
    rw [hnm, ← mulVec_mulVec]
    refine hkinv v _ _ ?_
    rw [mulVec_add, hkwt, hkfix v _ (fun c => hwtV v c _ (hIV v (hrI v b))), hHwt]
  have hnu : ∀ v x y, hJ (X.B.I.ε v) (uMat (n v) *ᵥ x) (uMat (n v) *ᵥ y) = hJ (X.B.I.ε v) x y :=
    fun v => hJ_unitary _ (uMat_unit _)

  have hmain : ∀ v y, (∀ i ∈ spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl), hJ (X.B.I.ε v) i y = 0) →
      (uMat (n v) - 1) *ᵥ y ∈ spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl) := by
    intro v y hy
    have hperp : ∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rvc X v p) ((uMat (n v) - 1) *ᵥ y) = 0 := fun p hp => by
      rw [sub_mulVec, one_mulVec, hJ_sub_right, ← hnu v (rvc X v p) y, hnp v p hp, sub_self]
    have hc : ∀ b, hJ (X.B.I.ε v) (wt v b) ((uMat (n v) - 1) *ᵥ y) = 0 := fun b => by
      have e : uMat (n v) *ᵥ (wt v b - r v b) = wt v b := by
        rw [mulVec_sub, hnwt, hnV v _ (hIV v (hrI v b)), add_sub_cancel_right]
      calc hJ (X.B.I.ε v) (wt v b) ((uMat (n v) - 1) *ᵥ y)
          = hJ (X.B.I.ε v) (wt v b) (uMat (n v) *ᵥ y) - hJ (X.B.I.ε v) (wt v b) y := by
            rw [sub_mulVec, one_mulVec, hJ_sub_right]
        _ = hJ (X.B.I.ε v) (uMat (n v) *ᵥ (wt v b - r v b)) (uMat (n v) *ᵥ y) - hJ (X.B.I.ε v) (wt v b) y := by
            rw [e]
        _ = 0 := by rw [hnu, hJ_sub_left, hy _ (hrI v b), sub_zero, sub_self]
    have := rad (hwt v) (hwo v) (hon v) (hN v).2.2 _ hperp
    simpa [hc] using this

  have hnU : n ∈ X.NinfU u := by
    intro v
    refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
    · show (uMat (n v) - 1) *ᵥ rvc X v (X.eX a) ∈ _
      rw [sub_mulVec, one_mulVec, hnp v _ (Formalism.L2.SG.CovariantRepresentation.basis_mem_fixedSubspace q a), sub_self]; exact zero_mem _
    · show (uMat (n v) - 1) *ᵥ rvc X v (X.zu u) ∈ _
      rw [sub_mulVec, one_mulVec, hnp v _ (Formalism.L2.SG.CovariantRepresentation.zu_mem_fixedSubspaceOfRepresentative q), sub_self]; exact zero_mem _
    · have h1 := hmain v y (fun i hi => hJ_Xs_w X v hy i (hIX v hi))
      show _ ∈ spanLt _ _
      unfold spanLt
      rw [Formalism.L2.SG.Pf.Level.image_lt_r]
      exact Xs_le_E X v (hIX v h1)
  have hnU' : q.1.1.1⁻¹ * n * q.1.1.1 ∈ X.NinfU u' := by
    intro v
    have hγ : ∀ p, uMat (q.1.1.1 v) *ᵥ rvc X v p = rvc X v (q.1.2 p) :=
      fun p => Formalism.L2.SG.CovariantRepresentation.rv_ratLink q.2.1 v p
    have hγi : uMat ((q.1.1.1 v)⁻¹) * uMat (q.1.1.1 v) = 1 := uMat_inv_mul'' _
    have hγu : ∀ x y, hJ (X.B.I.ε v) (uMat (q.1.1.1 v) *ᵥ x) (uMat (q.1.1.1 v) *ᵥ y) = hJ (X.B.I.ε v) x y :=
      hJ_unitary _ (uMat_unit _)
    have hm : uMat ((q.1.1.1⁻¹ * n * q.1.1.1) v) = uMat ((q.1.1.1 v)⁻¹) * uMat (n v) * uMat (q.1.1.1 v) := rfl
    have hconj : ∀ y, (uMat ((q.1.1.1⁻¹ * n * q.1.1.1) v) - 1) *ᵥ y =
        uMat ((q.1.1.1 v)⁻¹) *ᵥ ((uMat (n v) - 1) *ᵥ (uMat (q.1.1.1 v) *ᵥ y)) := fun y => by
      have hmat : uMat ((q.1.1.1 v)⁻¹) * uMat (n v) * uMat (q.1.1.1 v) - 1 =
          uMat ((q.1.1.1 v)⁻¹) * ((uMat (n v) - 1) * uMat (q.1.1.1 v)) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hγi, Matrix.mul_assoc]
      rw [hm, hmat, ← mulVec_mulVec, ← mulVec_mulVec]
    have hback : ∀ p, uMat ((q.1.1.1 v)⁻¹) *ᵥ rvc X v (q.1.2 p) = rvc X v p := fun p => by
      rw [← hγ, mulVec_mulVec, hγi, one_mulVec]
    have hXp : ∀ s ∈ spanAt X v (frq X q).fl.X,
        uMat ((q.1.1.1 v)⁻¹) *ᵥ s ∈ Submodule.span ℂ (Set.range fun a => rv X.B.I v (X.eR a)) := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, rfl⟩ := hx
        rw [Xp_span] at hp
        induction hp using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, rfl⟩ := hx
          show uMat ((q.1.1.1 v)⁻¹) *ᵥ rvc X v (q.1.2 (X.eX a)) ∈ _
          rw [hback]; exact Submodule.subset_span ⟨a, rfl⟩
        | zero =>
          show uMat ((q.1.1.1 v)⁻¹) *ᵥ rvc X v 0 ∈ _
          rw [rvc_zero, mulVec_zero]; exact zero_mem _
        | add x y _ _ hx hy =>
          show uMat ((q.1.1.1 v)⁻¹) *ᵥ rvc X v (x + y) ∈ _
          rw [rvc_add, mulVec_add]; exact add_mem hx hy
        | smul c x _ hx =>
          show uMat ((q.1.1.1 v)⁻¹) *ᵥ rvc X v (c • x) ∈ _
          rw [rvc_smul, mulVec_smul]; exact Submodule.smul_mem _ _ hx
      | zero => rw [mulVec_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx
    refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
    · show (uMat ((q.1.1.1⁻¹ * n * q.1.1.1) v) - 1) *ᵥ rvc X v (X.eX a) ∈ _
      rw [hconj, hγ, sub_mulVec, one_mulVec, hnp v _ (Formalism.L2.SG.CovariantRepresentation.ge_mem_fixedSubspace q a), sub_self, mulVec_zero]
      exact zero_mem _
    · show (uMat ((q.1.1.1⁻¹ * n * q.1.1.1) v) - 1) *ᵥ rvc X v (X.zu u') ∈ _
      rw [hconj, hγ, sub_mulVec, one_mulVec, hnp v _ (Formalism.L2.SG.CovariantRepresentation.gz_mem_fixedSubspace q), sub_self, mulVec_zero]
      exact zero_mem _
    · have hy2 : ∀ i ∈ spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl),
          hJ (X.B.I.ε v) i (uMat (q.1.1.1 v) *ᵥ y) = 0 := by
        intro i hi
        refine spanAt_orth X v _ _ (fun p hp => ?_) i (hIX' v hi)
        rw [Xp_span] at hp
        refine orth_span X v _ ?_ p hp
        rintro _ ⟨a, rfl⟩
        rw [← hγ, hγu]
        exact hy a
      have h1 := hmain v _ hy2
      show _ ∈ spanLt _ _
      unfold spanLt
      rw [Formalism.L2.SG.Pf.Level.image_lt_r, hconj]
      exact hXp _ (hIX' v h1)
  refine ⟨k, n, by rw [hndef, mul_inv_cancel_left], ⟨hnU, hnU'⟩,
    Formalism.L2.SG.CovariantRepresentation.fixNormC D X Y u u' t k hkFix, Set.range (Phi (fun v => X.B.I.ε v) wt hon),
    isCompact_range_Phi _ _ _, fun m => Phi_zpow_mem _ _ _ ⟨G, Gu⟩ m⟩
end Formalism.L2.SG.FixedDecomposition
