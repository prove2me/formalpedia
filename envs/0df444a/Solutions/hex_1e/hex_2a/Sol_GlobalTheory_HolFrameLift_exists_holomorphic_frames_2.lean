-- Prove2me | solution 2 for GlobalTheory.HolFrameLift.exists_holomorphic_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:25:41.656846+00:00
-- url     : https://prove2.me/submissions/fcd49a72-0653-4f2f-9483-985cb351f850

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_f4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendsto
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinates
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_HolFrameLift_det_mixRow_ne_zero
import Theorems.hex_04.hex_30.Thm_GlobalTheory_HolFrameLift_mix_col_eq
import Theorems.hex_27.hex_ce.Thm_GlobalTheory_HolFrameLift_mix_inv_row_eq
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_HolFrameLift_differentiableOn_mix
import Theorems.hex_67.hex_8d.Thm_GlobalTheory_HolFrameLift_differentiableOn_of_span
import Theorems.hex_5d.hex_cf.Thm_GlobalTheory_HolFrameLift_det_mixCol_ne_zero
import Theorems.hex_6d.hex_39.Thm_GlobalTheory_HolFrameLift_mem_dom_of_eq
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_c2.hex_be.Thm_GlobalTheory_PeriodLift_hermC_emb_inv_col
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_c0.hex_0f.Thm_PIW_FdPA_mem_dom_iff
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_7a.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_mem_dom_iff
import Theorems.hex_73.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_add_right
import Theorems.hex_b0.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_right
import Theorems.hex_93.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_FD_GramDeterminantReal_hermC_smul_right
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
import Theorems.hex_65.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_add_right
import Theorems.hex_29.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_right
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open NumberField
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolFrameLift
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.HolFrameLift
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (B : Set ℂ) (x₁ : ℂ → Frame X.Ψ r), (∀ w ∈ B, x₁ w ∈ X.dom) → (∀ v ∈ X.Λ, ∀ τ a, DifferentiableOn ℂ (fun w => GlobalTheory.GenericFrames.pc X (x₁ w) v τ a) B) → ∃ x : ℂ → Frame X.Ψ r, DifferentiableOn ℂ x B ∧ ∀ w ∈ B, x w ∈ X.dom ∧ ∀ v τ a, GlobalTheory.GenericFrames.pc X (x w) v τ a = GlobalTheory.GenericFrames.pc X (x₁ w) v τ a := by
  intro E _ _ _ r X B x₁ hdom hdiff
  have hemb_add : ∀ (τ : E →+* ℂ) (v v' : Fin r → E),
      Data.emb τ (v + v') = Data.emb τ v + Data.emb τ v' := by
    intro τ v v'
    funext k
    simp [Data.emb]
  have hemb_smul : ∀ (τ : E →+* ℂ) (c : E) (v : Fin r → E),
      Data.emb τ (c • v) = τ c • Data.emb τ v := by
    intro τ c v
    funext k
    simp [Data.emb]
  have hall : ∀ v τ a, DifferentiableOn ℂ (fun w => GlobalTheory.GenericFrames.pc X (x₁ w) v τ a) B := by
    intro v τ a
    by_cases ha : (a : ℕ) < X.p0
    · have key := differentiableOn_of_span (B := B) (X.Λ : Set (Fin r → E)) X.Λ_span
        (fun c => conj (τ.1 c))
        (fun w v => hermC τ.1 X.Gm (col (mat (x₁ w) τ) a) (Data.emb τ.1 v))
        (fun w v v' => by simp only [hemb_add, hermC_add_right])
        (fun w c v => by simp only [hemb_smul, hermC_smul_right])
        (by simp)
        (fun v hv => by simpa [GlobalTheory.GenericFrames.pc, ha] using hdiff v hv τ a) v
      simpa [GlobalTheory.GenericFrames.pc, ha] using key
    · have key := differentiableOn_of_span (B := B) (X.Λ : Set (Fin r → E)) X.Λ_span
        (fun c => τ.1 c)
        (fun w v => ((mat (x₁ w) τ)⁻¹ *ᵥ Data.emb τ.1 v) a)
        (fun w v v' => by simp only [hemb_add, Matrix.mulVec_add, Pi.add_apply])
        (fun w c v => by simp only [hemb_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul])
        (by simp)
        (fun v hv => by simpa [GlobalTheory.GenericFrames.pc, ha] using hdiff v hv τ a) v
      simpa [GlobalTheory.GenericFrames.pc, ha] using key
  have hcolD : ∀ τ : X.Ψ, ∀ a : Fin r, (a : ℕ) < X.p0 → ∀ k,
      DifferentiableOn ℂ (fun w => mat (x₁ w) τ k a) B := by
    intro τ a ha k
    have h := hall (fun b => cc (X.Gm⁻¹ b k)) τ a
    simp only [GlobalTheory.GenericFrames.pc, if_pos ha,
      GlobalTheory.PeriodLift.hermC_emb_inv_col τ.1 X.Gm X.Gm_det] at h
    exact h
  have hrowD : ∀ τ : X.Ψ, ∀ a : Fin r, ¬ (a : ℕ) < X.p0 → ∀ k,
      DifferentiableOn ℂ (fun w => (mat (x₁ w) τ)⁻¹ a k) B := by
    intro τ a ha k
    have he : Data.emb τ.1 (Pi.single k (1 : E)) = Pi.single k 1 := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [Data.emb]
      · simp [Data.emb, hj]
    have hv : ∀ w, GlobalTheory.GenericFrames.pc X (x₁ w) (Pi.single k 1) τ a = (mat (x₁ w) τ)⁻¹ a k := by
      intro w
      simp only [GlobalTheory.GenericFrames.pc, if_neg ha, he]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h := hall (Pi.single k 1) τ a
    simpa only [hv] using h
  choose P hPdet hP using X.signature
  have hdetA : ∀ w ∈ B, ∀ τ, (mat (x₁ w) τ).det ≠ 0 :=
    fun w hw τ => ((Data.mem_dom_iff X _).mp (hdom w hw) τ).1
  have hdetQ : ∀ w ∈ B, ∀ τ,
      (mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ)).det ≠ 0 :=
    fun w hw τ => det_mixCol_ne_zero X (hdom w hw) τ (hP τ)
  refine ⟨fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
      (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹, ?_, ?_⟩
  · refine differentiableOn_pi.mpr fun τ => differentiableOn_pi.mpr fun i =>
      differentiableOn_pi.mpr fun j => ?_
    exact differentiableOn_mix (fun a : Fin r => (a : ℕ) < X.p0) (P := P τ)
      (A := fun w => mat (x₁ w) τ) (fun w hw => hdetA w hw τ) (fun w hw => hdetQ w hw τ)
      (hcolD τ) (hrowD τ) i j
  · intro w hw
    have hmat : ∀ τ, mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ =
        mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ := fun τ => rfl
    have hcolEq : ∀ τ, ∀ a : Fin r, (a : ℕ) < X.p0 → ∀ k,
        mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ k a =
          mat (x₁ w) τ k a := by
      intro τ a ha k
      rw [hmat]
      exact mix_col_eq (fun a : Fin r => (a : ℕ) < X.p0) (hdetA w hw τ) (hdetQ w hw τ) ha k
    have hrowEq : ∀ τ, ∀ a : Fin r, ¬ (a : ℕ) < X.p0 → ∀ k,
        (mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ)⁻¹ a k =
          (mat (x₁ w) τ)⁻¹ a k := by
      intro τ a ha k
      rw [hmat]
      exact mix_inv_row_eq (fun a : Fin r => (a : ℕ) < X.p0) (hdetA w hw τ) (hdetQ w hw τ) ha k
    have hydet : ∀ τ, (mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ).det ≠ 0 := by
      intro τ
      rw [hmat, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact mul_ne_zero (hdetQ w hw τ)
        (inv_ne_zero (det_mixRow_ne_zero _ (hdetA w hw τ) (hdetQ w hw τ)))
    refine ⟨mem_dom_of_eq X (hdom w hw) hydet hcolEq hrowEq, ?_⟩
    intro v τ a
    by_cases ha : (a : ℕ) < X.p0
    · have hcol : col (mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
          (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ) a =
          col (mat (x₁ w) τ) a := by
        funext k
        exact hcolEq τ a ha k
      simp only [GlobalTheory.GenericFrames.pc, if_pos ha]
      rw [hcol]
    · simp only [GlobalTheory.GenericFrames.pc, if_neg ha, Matrix.mulVec, dotProduct, hrowEq τ a ha]
end GlobalTheory.HolFrameLift
