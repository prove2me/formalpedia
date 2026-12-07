-- Prove2me | solution 1 for GlobalTheory.ArchRec.ZetaTransfer.zetaLaw_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:18:11.182747+00:00
-- url     : https://prove2.me/submissions/743fef4c-1aa1-49c9-b9d5-3b3ef04f0ace

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoverHaarPushforwardSignatureUnitaryGroupStatement
import Definitions.hex_59.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelJointHarmonicsFormNormalisationUniqueneStatement
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIntegralModelOfCover
import Theorems.hex_e0.hex_7f.Thm_GlobalTheory_ArchRec_ZetaTransfer_transfer
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_54.hex_1a.Thm_GlobalTheory_FockCompare_RealChart_continuous_emb
import Theorems.hex_a0.hex_ab.Thm_GlobalTheory_FockEmbExp_continuous_emb
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_5a.hex_db.Thm_GlobalTheory_JointHarm_BlockHW_mul
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_ae.hex_7a.Thm_GlobalTheory_SmoothAutCheck_mul_conj
import Theorems.hex_93.hex_4d.Thm_GlobalTheory_T_cover_haar_pushforward_signatureUnitaryGroup
import Theorems.hex_7a.hex_a9.Thm_GlobalTheory_T_fockModel_jointHarmonics_form_normalisation_uniqueness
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
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.ZetaTransfer
namespace GlobalTheory.ArchRec.ZetaTransfer
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (W : HSp D) (S' : D.what₂.Tau → SPar) (N : DSModel W S') (τ : D.what₂.Tau) (ι Z : Type) (A : Mn V.rank → (Z → ℂ) → (Z → ℂ)) (B : Mn W.rank → (Z → ℂ) → (Z → ℂ)) (pt : MvPolynomial ι ℂ → (Z → ℂ)) (ip : (Z → ℂ) → (Z → ℂ) → ℂ) (X : ProvA) (p q r s : ℕ) (lam : Ix p q → ℚ) (lam' : Ix r s → ℚ) (κ : MvPolynomial ι ℂ ≃ₗ[ℂ] Pol p q r s) (c : ℚ) (m : ℤ) (br : Bool) (e : Ix p q ≃ Fin W.rank) (e' : Ix r s ≃ Fin V.rank) (u : kfin N τ → (X.ds p q lam).HK.V) (K : ℝ), ARi X lam lam' → (∀ v, UnitHW (X.ds p q lam) (blattner lam) v → Integrable (eFun (X.ds p q lam) v) (X.grp p q).haar) → KTie (X.ds p q lam) N τ lam c br false e u → SignCompat (M.ε τ) e' → (m : ℚ) = 2 * c → Coef (X.fock p q r s) B pt ip κ (phiFr (N.fr τ) br e) m K → (∀ Φ, IsJoint M τ A pt N B Φ → CJoint (fockAct1 p q r s) (fockAct2 p q r s) (blattner lam) (blattner lam') (κ Φ)) → ZetaLaw M τ A pt N B ip := by
  intro D V S M W S' N τ ι Z A B pt ip X p q r s lam lam' κ c m br e e' u K hA hI hT hS hm hC hJ
  intro Φ hΦ v hv μ hμ
  obtain ⟨hsc, -, -⟩ := hT.ord
  obtain ⟨π, c0, hc0, humat, hq, hπm, hmap⟩ :=
    GlobalTheory.T.cover_haar_pushforward_signatureUnitaryGroup p q W.rank (X.grp p q) (N.ε τ) e br μ hsc hμ
  have huv : UnitHW (X.ds p q lam) (blattner lam) (u v) := (hT.hi v).1 hv
  have huv1 : ‖(X.ds p q lam).ι (u v)‖ = 1 := by
    obtain ⟨-, h⟩ := huv
    exact h
  have hv1 : ‖(v : N.H τ)‖ = 1 := by
    obtain ⟨h, -⟩ := hv
    exact h
  obtain ⟨hK, hC1, hC2⟩ := hC
  obtain ⟨-, hA2⟩ := hA
  obtain ⟨c', hc', hJHW⟩ :=
    (GlobalTheory.T.fockModel_jointHarmonics_form_normalisation_uniqueness X p q r s (blattner lam) (blattner lam')).2.1 (κ Φ) (hJ Φ hΦ)
  obtain ⟨hIntC, hEqC, hPosC, hCpt⟩ := hA2 _ (u v) hJHW huv

  have hFc : ∀ x, Continuous fun g : (X.grp p q).G => (X.fock p q r s).π (g, 1) x := by
    intro x
    have h1 := (X.fock p q r s).7 x
    have h2 := GlobalTheory.FockEmbExp.continuous_emb (X.fock p q r s)
    have h3 : Continuous fun g : (X.grp p q).G => ((g, 1) : (X.grp p q).G × (X.grp r s).G) := by fun_prop
    exact h1.comp (h2.comp h3)
  have hmc : Continuous fun g => mcoef (X.ds p q lam) (u v) g := by
    show Continuous fun g => ⟪(X.ds p q lam).ι (u v), (X.ds p q lam).U.π g ((X.ds p q lam).ι (u v))⟫_ℂ
    exact continuous_const.inner ((X.ds p q lam).U.cont _)
  have hsqc : Continuous fun g : (X.grp p q).G => (((X.grp p q).sq g : ℂˣ) : ℂ) ^ m :=
    (GlobalTheory.RealPar.Cover.continuous_sq (T := X.grp p q)).zpow₀ m fun g => Or.inl (X.grp p q |>.sq g).ne_zero
  have hsq : ∀ g : (X.grp p q).G,
      (((X.grp p q).sq g : ℂˣ) : ℂ) ^ m * star ((((X.grp p q).sq g : ℂˣ) : ℂ) ^ m) = 1 := by
    intro g
    have h1 := GlobalTheory.RealPar.Cover.norm_sq (T := X.grp p q) g
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, _root_.norm_zpow, h1, _root_.one_zpow]
    norm_num

  have hcoef : ∀ g, ⟪(v : N.H τ), N.σ τ (umat (π g)) v⟫_ℂ =
      (((X.grp p q).sq g : ℂˣ) : ℂ) ^ m * mcoef (X.ds p q lam) (u v) g := by
    intro g
    rw [humat g]
    exact hT.coef m hm g v v

  have hip : ∀ g, ip (B ((N.fr τ)⁻¹ * umat (π g) * N.fr τ) (pt Φ)) (pt Φ) =
      (K : ℂ) * (((X.grp p q).sq g : ℂˣ) : ℂ) ^ m *
        ⟪(X.fock p q r s).ι (κ Φ), (X.fock p q r s).π (g, 1) ((X.fock p q r s).ι (κ Φ))⟫_ℂ := by
    intro g
    rw [humat g]
    exact hC2 g Φ Φ
  have hscal : ∀ g, ⟪(X.fock p q r s).ι ((c' : ℂ) • κ Φ),
      (X.fock p q r s).π (g, 1) ((X.fock p q r s).ι ((c' : ℂ) • κ Φ))⟫_ℂ =
      (c' : ℂ) ^ 2 * ⟪(X.fock p q r s).ι (κ Φ), (X.fock p q r s).π (g, 1) ((X.fock p q r s).ι (κ Φ))⟫_ℂ := by
    intro g
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  have hc2 : ((c' : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc'.ne')
  have hc2' : ((c' : ℂ) ^ 2)⁻¹ * (c' : ℂ) ^ 2 = 1 := _root_.inv_mul_cancel₀ hc2

  have hkc : Continuous fun g : (X.grp p q).G => (K : ℂ) * ((c' : ℂ) ^ 2)⁻¹ *
      (⟪(X.fock p q r s).ι ((c' : ℂ) • κ Φ),
        (X.fock p q r s).π (g, 1) ((X.fock p q r s).ι ((c' : ℂ) • κ Φ))⟫_ℂ *
        star (mcoef (X.ds p q lam) (u v) g)) :=
    continuous_const.mul ((continuous_const.inner (hFc _)).mul hmc.star)
  have hki : Integrable (fun g : (X.grp p q).G => (K : ℂ) * ((c' : ℂ) ^ 2)⁻¹ *
      (⟪(X.fock p q r s).ι ((c' : ℂ) • κ Φ),
        (X.fock p q r s).π (g, 1) ((X.fock p q r s).ι ((c' : ℂ) • κ Φ))⟫_ℂ *
        star (mcoef (X.ds p q lam) (u v) g))) (X.grp p q).haar :=
    hIntC.const_mul _
  have hfk : ∀ g, (fun g' : Formalism.REAL.UJ (N.ε τ) => ip (B (ofFr N τ (umat g')) (pt Φ)) (pt Φ) *
      star (Formalism.MainNotions.S.coefOn (ε := N.ε τ) (N.σ τ) (v : N.H τ) v g')) (π g) =
      (K : ℂ) * ((c' : ℂ) ^ 2)⁻¹ *
      (⟪(X.fock p q r s).ι ((c' : ℂ) • κ Φ),
        (X.fock p q r s).π (g, 1) ((X.fock p q r s).ι ((c' : ℂ) • κ Φ))⟫_ℂ *
        star (mcoef (X.ds p q lam) (u v) g)) := by
    intro g
    show ip (B ((N.fr τ)⁻¹ * umat (π g) * N.fr τ) (pt Φ)) (pt Φ) *
      star ⟪(v : N.H τ), N.σ τ (umat (π g)) v⟫_ℂ = _
    rw [hip g, hcoef g, hscal g, _root_.star_mul']
    linear_combination
      ((K : ℂ) * ⟪(X.fock p q r s).ι (κ Φ), (X.fock p q r s).π (g, 1) ((X.fock p q r s).ι (κ Φ))⟫_ℂ *
        star (mcoef (X.ds p q lam) (u v) g)) * (hsq g - hc2')
  obtain ⟨hfi, hfe⟩ := transfer (f := (fun g' : Formalism.REAL.UJ (N.ε τ) => ip (B (ofFr N τ (umat g')) (pt Φ)) (pt Φ) *
      star (Formalism.MainNotions.S.coefOn (ε := N.ε τ) (N.σ τ) (v : N.H τ) v g'))) hc0 hq hπm hmap hkc hfk hki
  rw [integral_const_mul, hEqC] at hfe

  have hk1c : Continuous fun g : (X.grp p q).G =>
      (((X.grp p q).sq g : ℂˣ) : ℂ) ^ m * mcoef (X.ds p q lam) (u v) g := hsqc.mul hmc
  have hfd : ((X.ds p q lam).fdeg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (X.ds p q lam).fdeg_pos.ne'
  have hk1i : Integrable (fun g : (X.grp p q).G =>
      (((X.grp p q).sq g : ℂˣ) : ℂ) ^ m * mcoef (X.ds p q lam) (u v) g) (X.grp p q).haar := by
    refine ((hI (u v) huv).const_mul ((X.ds p q lam).fdeg : ℂ)⁻¹).mono hk1c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => le_of_eq ?_)
    show _ = ‖((X.ds p q lam).fdeg : ℂ)⁻¹ * (((X.ds p q lam).fdeg : ℂ) * star (mcoef (X.ds p q lam) (u v) g))‖
    rw [← mul_assoc, _root_.inv_mul_cancel₀ hfd, one_mul, norm_star, _root_.norm_mul, _root_.norm_zpow,
      GlobalTheory.RealPar.Cover.norm_sq, _root_.one_zpow, one_mul]
  have hk1f : ∀ g, (fun g' : Formalism.REAL.UJ (N.ε τ) =>
      Formalism.MainNotions.S.coefOn (ε := N.ε τ) (N.σ τ) (v : N.H τ) v g') (π g) =
      (((X.grp p q).sq g : ℂˣ) : ℂ) ^ m * mcoef (X.ds p q lam) (u v) g := hcoef
  refine ⟨(transfer (f := (fun g' : Formalism.REAL.UJ (N.ε τ) => Formalism.MainNotions.S.coefOn (ε := N.ε τ) (N.σ τ) (v : N.H τ) v g')) hc0 hq hπm hmap hk1c hk1f hk1i).1, hfi, ?_, ?_⟩
  · refine ⟨(c0 : ℝ)⁻¹ * ((K : ℝ) * (c' ^ 2)⁻¹ *
      (‖opE (X.grp p q) (fun g => (X.fock p q r s).π (g, 1)) (eFun (X.ds p q lam) (u v))
          ((X.fock p q r s).ι ((c' : ℂ) • κ Φ))‖ ^ 2 / (X.ds p q lam).fdeg)), ?_, ?_⟩
    · have h0 : (0 : ℝ) < c0 := lt_of_le_of_ne c0.2 (fun h => hc0 (NNReal.coe_eq_zero.mp h.symm))
      have h1 := (X.ds p q lam).fdeg_pos
      positivity
    · rw [hfe]
      push_cast
      ring
  · intro hall d hd
    have hs0 : r = 0 ∨ s = 0 := by
      right
      by_contra hs
      have h := hS (Sum.inr ⟨0, Nat.pos_of_ne_zero hs⟩)
      rw [hall] at h
      simp at h
    obtain ⟨hopE, hEq1⟩ := hCpt hs0
    rw [hopE] at hEqC

    have hn : ‖(X.fock p q r s).ι ((c' : ℂ) • κ Φ)‖ ^ 2 = 1 := by
      have h := hEqC.symm.trans hEq1
      have h' : ‖(X.fock p q r s).ι ((c' : ℂ) • κ Φ)‖ ^ 2 / (X.ds p q lam).fdeg =
          ((X.ds p q lam).fdeg)⁻¹ := by exact_mod_cast h
      have hfd' := (X.ds p q lam).fdeg_pos
      field_simp at h'
      linarith
    have hn' : (c' : ℂ) ^ 2 * ⟪(X.fock p q r s).ι (κ Φ), (X.fock p q r s).ι (κ Φ)⟫_ℂ = 1 := by
      rw [map_smul, _root_.norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc', _root_.mul_pow] at hn
      rw [inner_self_eq_norm_sq_to_K]
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) hn
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one] at h2
      exact h2

    obtain ⟨hd0, hd1⟩ := hd
    have hsch := (X.ds p q lam).schur ((X.ds p q lam).ι (u v)) ((X.ds p q lam).ι (u v))
    have hk2c : Continuous fun g : (X.grp p q).G =>
        ((‖⟪(X.ds p q lam).ι (u v), (X.ds p q lam).U.π g ((X.ds p q lam).ι (u v))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.inner ((X.ds p q lam).U.cont _)).norm.pow 2)
    have hk2i : Integrable (fun g : (X.grp p q).G =>
        ((‖⟪(X.ds p q lam).ι (u v), (X.ds p q lam).U.π g ((X.ds p q lam).ι (u v))⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
        (X.grp p q).haar := hsch.1.ofReal
    have hk2f : ∀ g, (fun g' : Formalism.REAL.UJ (N.ε τ) =>
        Formalism.MainNotions.S.coefOn (ε := N.ε τ) (N.σ τ) (v : N.H τ) v g' *
          star (Formalism.MainNotions.S.coefOn (ε := N.ε τ) (N.σ τ) (v : N.H τ) v g')) (π g) =
        ((‖⟪(X.ds p q lam).ι (u v), (X.ds p q lam).U.π g ((X.ds p q lam).ι (u v))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro g
      show ⟪(v : N.H τ), N.σ τ (umat (π g)) v⟫_ℂ * star ⟪(v : N.H τ), N.σ τ (umat (π g)) v⟫_ℂ = _
      rw [hcoef g, _root_.star_mul']
      have hm2 : mcoef (X.ds p q lam) (u v) g * star (mcoef (X.ds p q lam) (u v) g) =
          ((‖⟪(X.ds p q lam).ι (u v), (X.ds p q lam).U.π g ((X.ds p q lam).ι (u v))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        show ⟪(X.ds p q lam).ι (u v), (X.ds p q lam).U.π g ((X.ds p q lam).ι (u v))⟫_ℂ *
          star ⟪(X.ds p q lam).ι (u v), (X.ds p q lam).U.π g ((X.ds p q lam).ι (u v))⟫_ℂ = _
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination (mcoef (X.ds p q lam) (u v) g * star (mcoef (X.ds p q lam) (u v) g)) * hsq g + hm2
    have hfd2 := (transfer (f := (fun g' : Formalism.REAL.UJ (N.ε τ) => Formalism.MainNotions.S.coefOn (ε := N.ε τ) (N.σ τ) (v : N.H τ) v g' *
          star (Formalism.MainNotions.S.coefOn (ε := N.ε τ) (N.σ τ) (v : N.H τ) v g'))) hc0 hq hπm hmap hk2c hk2f hk2i).2
    beta_reduce at hfd2
    rw [integral_complex_ofReal, hsch.2, huv1, (hd1 v v v v).2, inner_self_eq_norm_sq_to_K, hv1] at hfd2
    rw [hfe, hopE, hn, hC1 Φ Φ, eq_inv_of_mul_eq_one_right hn']
    have hd0' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
    have hc0' : ((c0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc0)
    push_cast at hfd2 ⊢
    linear_combination (-(K : ℂ) * ((c' : ℂ) ^ 2)⁻¹) * hfd2
end GlobalTheory.ArchRec.ZetaTransfer
