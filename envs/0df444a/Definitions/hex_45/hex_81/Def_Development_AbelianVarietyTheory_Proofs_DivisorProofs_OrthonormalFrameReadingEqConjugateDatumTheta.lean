-- Prove2me | Definitions.hex_45.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalFrameReadingEqConjugateDatumTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalFrameReadingEqConjugateDatumTheta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:43:31.27143+00:00
-- url     : https://prove2.me/theorems/45819911-131b-5a8a-a709-71702e04e1d4
-- title:
--   Orthonormal Frame Reading Eq Conjugate Datum Theta
-- statement:
--   Definitions and structural lemmas for Orthonormal Frame Reading Eq Conjugate Datum Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalFrameReadingEqConjugateDatumTheta.lean

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_76.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemImageConjugate
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_ac.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CompactEntryBounds
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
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
import Theorems.hex_34.hex_2b.Thm_Formalism_L2_Pj_gram_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_81.hex_7f.Thm_GlobalTheory_FlagMahler_gram_stab
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_MajInv_gram_stab
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_d5.hex_96.Thm_GlobalTheory_UnitFrames_exists_upper_conj_eq_signature
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_ea.hex_22.Thm_PIW_FdPA_orthonormal_domain
import Theorems.hex_40.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_FD_CompactEntryBounds_gram_stab
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul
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
import Theorems.hex_03.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_FD_gram_isHermitian
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.AdTh.ToKer
open GlobalTheory.Ker.ConjDatum
section Generic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem herm_neg (G : Matrix (Fin r) (Fin r) E) (x y : Fin r → E) : herm (-G) x y = -herm G x y := by
  simp [herm, Finset.sum_neg_distrib]
omit [NumberField E] [IsCMField E] in
theorem hermC_neg (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (x y : Fin r → ℂ) :
    hermC τ (-G) x y = -hermC τ G x y := by
  simp [hermC, Finset.sum_neg_distrib]
omit [NumberField E] [IsCMField E] in
theorem gram_neg (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (P : Matrix (Fin r) (Fin r) ℂ) :
    FD.gram τ (-G) P = -FD.gram τ G P := by
  ext a b
  simp [FD.gram, hermC_neg]
omit [NumberField E] [IsCMField E] in
theorem gram_submatrix (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (P : Matrix (Fin r) (Fin r) ℂ)
    (π : Fin r → Fin r) : FD.gram τ G (P.submatrix id π) = (FD.gram τ G P).submatrix π π := rfl
theorem isUStab_neg (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (γ : GL (Fin r) E) :
    IsUStab (-G) Λ γ ↔ IsUStab G Λ γ := by
  simp only [IsUStab, herm_neg, neg_inj]
abbrev sg (r p : ℕ) : Matrix (Fin r) (Fin r) ℂ := diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)
theorem sg_submatrix {p q : ℕ} (π : Fin r ≃ Fin r) (h : ∀ i, ((π i : ℕ) < p ↔ ¬ (i : ℕ) < q)) :
    (sg r p).submatrix π π = -sg r q := by
  rw [submatrix_diagonal_equiv, diagonal_neg]
  congr 1
  funext a
  simp only [Function.comp_apply, sgn, h]
  split_ifs <;> simp
theorem sg_sq (p : ℕ) : sg r p * sg r p = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  unfold sgn
  split_ifs <;> simp
theorem det_submatrix_ne {P : Matrix (Fin r) (Fin r) ℂ} (h : P.det ≠ 0) (π : Fin r ≃ Fin r) :
    (P.submatrix id π).det ≠ 0 := by
  rw [Matrix.det_permute']
  refine mul_ne_zero ?_ h
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
theorem lower_of_isometry {p : ℕ} {c : Matrix (Fin r) (Fin r) ℂ} (hc : c.BlockTriangular id)
    (h : cᵀ * sg r p * c.map (starRingEnd ℂ) = sg r p) {a b : Fin r} (hab : a < b) : c a b = 0 := by
  have h1 : (sg r p * cᵀ * sg r p) * c.map (starRingEnd ℂ) = 1 := by
    rw [Matrix.mul_assoc (sg r p), Matrix.mul_assoc (sg r p), h, sg_sq]
  have hc' : (c.map (starRingEnd ℂ)).BlockTriangular id := fun i j hij => by
    rw [map_apply, hc hij, map_zero]
  have := invertibleOfLeftInverse _ _ h1
  have h2 := Matrix.blockTriangular_inv_of_blockTriangular hc' (show id a < id b from hab)
  rw [Matrix.inv_eq_left_inv h1, mul_diagonal, diagonal_mul, transpose_apply] at h2
  have hs : ∀ i : Fin r, ((sgn p (i : ℕ) : ℝ) : ℂ) ≠ 0 := fun i => by
    unfold sgn
    split_ifs <;> simp
  simpa [hs] using h2
theorem rev_blocks {p : ℕ} (hp : p ≤ r) (i : Fin r) :
    (((Fin.revPerm i : Fin r) : ℕ) < r - p ↔ ¬ (i : ℕ) < p) := by
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega
theorem free_neg (X : Data E r) (γ : GL (Fin r) E) (hγ : γ ∈ X.Γ) (x : Frame X.Ψ r)
    (hx : x ∈ GG X.Ψ (-X.Gm) (r - X.p0)) (b : Frame X.Ψ r) (hb : b ∈ Bor X.Ψ r) (h : lact γ x = rmul x b) :
    γ = 1 := by
  have hG : ∀ a b, cc ((-X.Gm) a b) = (-X.Gm) b a := fun a b => by
    rw [neg_apply, neg_apply, ← X.Gm_herm a b, cc, cc, map_neg]
  choose b0 h0 h1 h2 using fun τ : X.Ψ => GlobalTheory.UnitFrames.exists_upper_conj_eq_signature (r - X.p0) _
    (gram_isHermitian τ.1 hG (mat x τ)) (hx τ).2
  simp only [← FrameDegreeData.gram_mul] at h2
  have hu : ∀ τ, IsUnit (b0 τ).det := fun τ => isUnit_iff_ne_zero.2 (h0 τ)
  let c : X.Ψ → Matrix (Fin r) (Fin r) ℂ := fun τ => (b0 τ)⁻¹ * mat b τ * b0 τ
  have hc : ∀ τ : X.Ψ, (γ : Matrix (Fin r) (Fin r) E).map τ.1 * (mat x τ * b0 τ) = mat x τ * b0 τ * c τ := by
    intro τ
    have h3 : (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ = mat x τ * mat b τ := congrFun h τ
    simp only [c, ← Matrix.mul_assoc, h3]
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ (hu τ)]
  have hlow : ∀ τ a a', a < a' → c τ a a' = 0 := by
    intro τ a a' haa
    refine lower_of_isometry (p := r - X.p0) ?_ ?_ haa
    · have := Matrix.invertibleOfIsUnitDet _ (hu τ)
      exact ((Matrix.blockTriangular_inv_of_blockTriangular (h1 τ)).mul
        (fun i j hij => (hb τ).2 i j hij)).mul (h1 τ)
    · have h4 := FrameDegreeData.gram_mul τ.1 (-X.Gm) (mat x τ * b0 τ) (c τ)
      rw [← hc, gram_neg, CompactEntryBounds.gram_stab X (X.Γ_stab γ hγ).1, ← gram_neg, h2] at h4
      exact h4.symm
  refine X.Γ_free γ hγ (fun τ => (mat x τ * b0 τ).submatrix id Fin.revPerm) (PIW.FdPA.orthonormal_domain r X _ ?_)
    (fun τ => (c τ).submatrix Fin.revPerm Fin.revPerm) (fun τ => ⟨?_, fun a a' haa => ?_⟩) ?_
  · intro τ
    change FD.gram τ.1 X.Gm ((mat x τ * b0 τ).submatrix id Fin.revPerm) = sg r X.p0
    rw [gram_submatrix, ← neg_neg (FD.gram _ _ _), ← gram_neg, h2]
    exact (congrArg Neg.neg (sg_submatrix _ (rev_blocks X.p0_le))).trans (neg_neg _)
  · change ((c τ).submatrix Fin.revPerm Fin.revPerm).det ≠ 0
    rw [det_submatrix_equiv_self, det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ (hu τ)).ne_zero (hb τ).1) (h0 τ)
  · exact hlow τ _ _ (Fin.rev_lt_rev.2 haa)
  · funext τ
    change (γ : Matrix (Fin r) (Fin r) E).map τ.1 * (mat x τ * b0 τ).submatrix id Fin.revPerm =
      (mat x τ * b0 τ).submatrix id Fin.revPerm * (c τ).submatrix Fin.revPerm Fin.revPerm
    rw [submatrix_mul_equiv, ← hc]
    rfl
def negData (X : Data E r) : Data E r where
  Ψ := X.Ψ
  cmType := X.cmType
  Gm := -X.Gm
  Gm_herm a b := by rw [neg_apply, neg_apply, ← X.Gm_herm a b, cc, cc, map_neg]
  Gm_det := by
    rw [det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) X.Gm_det
  p0 := r - X.p0
  p0_le := Nat.sub_le _ _
  signature τ := by
    obtain ⟨P, h1, h2⟩ := X.signature τ
    refine ⟨P.submatrix id Fin.revPerm, det_submatrix_ne h1 _, ?_⟩
    rw [gram_neg, gram_submatrix, h2, sg_submatrix (q := r - X.p0), neg_neg]
    intro i
    have := X.p0_le
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  Λ := X.Λ
  Λ_fg := X.Λ_fg
  Λ_span := X.Λ_span
  den := X.den
  den_ne := X.den_ne
  Λ_int x hx y hy := by
    rw [herm_neg, mul_neg]
    exact (X.Λ_int x hx y hy).neg
  Γ := X.Γ
  Γ_stab γ hγ := (isUStab_neg _ _ _).2 (X.Γ_stab γ hγ)
  Γ_index := by simpa only [isUStab_neg] using X.Γ_index
  Γ_free := free_neg X
  χ := X.χ
  χ_mul := X.χ_mul
  χ_add := X.χ_add
  χ_fin := X.χ_fin
  ξ0 := X.ξ0
  ξ0_im := X.ξ0_im
  ξ0_ne := X.ξ0_ne
  κ0 := X.κ0
  κ0_xi := X.κ0_xi
  κ0_sign := X.κ0_sign
  m := X.m
  m_pos := X.m_pos
  transv ξ hξ h0 s hs hi := by
    rw [herm_neg, neg_eq_zero] at h0
    obtain ⟨γ, h1, h2⟩ := X.transv ξ hξ h0 (-s) (by unfold cc at hs ⊢; rw [map_neg, hs]) hi.neg
    refine ⟨γ, h1, ?_⟩
    rw [h2]
    ext a b
    simp [transvMat, Finset.sum_neg_distrib]
end Generic
section Blocks
variable {p q r : ℕ}
def blockPerm (hq : p + q = r) : Fin r ≃ Fin r :=
  (finSumFinEquiv.trans (finCongr ((add_comm q p).trans hq))).symm.trans (rowIdx hq)
end Blocks
section Junction
variable {D : D7} {V W : HSp D} {X : Data D.host.E W.rank}
variable (t : D.what₂.Tau ≃ X.Ψ) (ht : ∀ ρ, (t ρ).1 = tauE D ρ)
include ht
variable (C : GlobalTheory.Ker.Ctx V W) (hM : IsMod W rfl X) (hq : X.p0 + C.X.p0 = W.rank)
  {x : Frame X.Ψ W.rank} (hx : IsONFr X x) {B : C.Bas}
  (hB : ∀ ρ, B ρ = (mat x (t ρ)).submatrix id (blockPerm hq))
include hM hx hB
variable (idx : Fin C.g ≃ X.Ψ × Fin W.rank)
  (hi : ∀ j, C.idx j = (C.m.e (t.symm (idx j).1), (blockPerm hq).symm (idx j).2))
include hi
variable (bas : (Fin C.g ⊕ Fin C.g → ℤ) ≃ₗ[ℤ] X.Λ) (hb : ∀ a, (C.bas a : Fin W.rank → D.host.E) = bas a)
include hb
end Junction
end GlobalTheory.AdTh.ToKer
end


