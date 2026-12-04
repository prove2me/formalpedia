-- Prove2me | solution 1 for Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives.mul_s2_mem_Qbar_of_isogenyFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:12:47.76546+00:00
-- url     : https://prove2.me/submissions/3ed38212-9f1e-4676-b346-dabe4462be4b

import Mathlib
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_7b.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjTheta0
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Theorems.hex_71.hex_e2.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_add
import Theorems.hex_5a.hex_e0.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_neg
import Theorems.hex_12.hex_7c.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_sub
import Theorems.hex_db.hex_d2.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_mul
import Theorems.hex_85.hex_ec.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_one
import Theorems.hex_0f.hex_78.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_X
import Theorems.hex_16.hex_6f.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_pow
import Theorems.hex_48.hex_d6.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_nsmul
import Theorems.hex_98.hex_74.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_rescale
import Theorems.hex_06.hex_d3.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_dblInt
import Theorems.hex_a3.hex_d9.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_mvExp
import Theorems.hex_65.hex_85.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_tri_alg
import Theorems.hex_ef.hex_00.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_prod_expand
import Theorems.hex_13.hex_d7.Thm_P2M_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_rescale_C__9e9413c179be
import Theorems.hex_cd.hex_d2.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_coeff_mvExp_gauss
import Theorems.hex_93.hex_9f.Thm_Formalism_DworkPowerSeriesWeights_constantCoeff_mvExp
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c1.hex_a9.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_constantCoeff_mvExp
import Theorems.hex_af.hex_db.Thm_Formalism_InvariantFactorPaths_G7_coeff_mvExp
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_c7.hex_d9.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_constantCoeff_mvExp
import Theorems.hex_97.hex_88.Thm_Formalism_L2_Th1_C_coeff_mvExp
import Theorems.hex_d6.hex_dc.Thm_Formalism_L2_Th1_C_constantCoeff_mvExp
import Theorems.hex_2b.hex_e9.Thm_Formalism_L2_Th1_C_mvExp_add
import Theorems.hex_3d.hex_f0.Thm_Formalism_L2_Th1_C_mvExp_mul_neg
import Theorems.hex_bf.hex_07.Thm_Formalism_L2_Th1_C_mvExp_neg
import Theorems.hex_22.hex_a6.Thm_Formalism_L2_Th1_C_mvExp_nsmul
import Theorems.hex_f4.hex_64.Thm_Formalism_L2_Th1_C_rescale_mvExp
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_1b.hex_bd.Thm_P2M_Formalism_L2_Th1_A_WpSh_rescale_C__e9f3bb5ac876
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Sigma
open Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives
open PowerSeries
open Formalism.L2.Th1.C (mvExp mvExp_add mvExp_neg mvExp_nsmul mvExp_mul_neg rescale_mvExp coeff_mvExp constantCoeff_mvExp)
namespace Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives
theorem _root_.solution (e : PowerSeries ℂ) (he : InQ e) (s α : ℂ) (hα : α ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (hα0 : α ≠ 0)
    {ι : Type} [Fintype ι] (c : ι → ℂ) (hI : Formalism.L2.Th1.C.IsogenyFormula e s c α) :
    (((Fintype.card ι + 1 : ℕ) : ℂ) - α ^ 2) * s ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Formalism.L2.Th1.C.dblInt e := ⟨_, rfl⟩
  obtain ⟨lm, hlm⟩ : ∃ lm, lm = Formalism.L2.Th1.C.lam e s := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : PowerSeries ℂ, Φ = mvExp (-lm) := ⟨_, rfl⟩
  obtain ⟨Pi, hPi⟩ : ∃ Pi : PowerSeries ℂ, Pi = ∏ P, Formalism.L2.Th1.C.wpShift e (c P) := ⟨_, rfl⟩
  have hD0 : constantCoeff D = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hD]
    unfold Formalism.L2.Th1.C.dblInt
    rw [coeff_mk]; simp
  have hlmD : lm = D + C (s / 2) * X ^ 2 := by rw [hlm, hD]; rfl
  have hlm0 : constantCoeff lm = 0 := by
    rw [hlmD, map_add, hD0, map_mul, map_pow, constantCoeff_X]; simp
  have hnl0 : constantCoeff (-lm) = 0 := by rw [map_neg, hlm0, neg_zero]

  have h1 : (rescale α Φ) ^ 2 = Φ ^ (2 * (n + 1)) * Pi := by
    have hI' := hI
    unfold Formalism.L2.Th1.C.IsogenyFormula Formalism.L2.Th1.C.sgStar at hI'
    rw [← hlm, ← hΦ, ← hPi, ← hn, map_mul, rescale_X] at hI'
    have hne : (C (α ^ 2) * X ^ (2 * n + 2) : PowerSeries ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero _ X_ne_zero)
      intro h0
      have := congrArg (coeff 0) h0
      rw [coeff_C, if_pos rfl, map_zero] at this
      exact hα0 (pow_eq_zero_iff (by norm_num) |>.1 this)
    have key : C (α ^ 2) * X ^ (2 * n + 2) * ((rescale α Φ) ^ 2 - Φ ^ (2 * (n + 1)) * Pi) = 0 := by
      rw [map_pow] at hI' ⊢
      linear_combination hI'
    exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)

  have hr0 : constantCoeff (rescale α (-lm)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hnl0, mul_zero]
  have ha0 : constantCoeff ((2 * (n + 1)) • (-lm)) = 0 := by rw [map_nsmul, hnl0, smul_zero]
  have hna0 : constantCoeff (-((2 * (n + 1)) • (-lm))) = 0 := by rw [map_neg, ha0, neg_zero]
  have hb0 : constantCoeff (2 • rescale α (-lm)) = 0 := by rw [map_nsmul, hr0, smul_zero]
  have ha : (mvExp ((2 * (n + 1)) • (-lm)) : PowerSeries ℂ) = Φ ^ (2 * (n + 1)) := by
    rw [hΦ]; exact mvExp_nsmul hnl0 _
  have hb : (mvExp (2 • rescale α (-lm)) : PowerSeries ℂ) = (rescale α Φ) ^ 2 := by
    rw [hΦ, rescale_mvExp hnl0 α]; exact mvExp_nsmul hr0 2
  have h2 : Pi = mvExp (-((2 * (n + 1)) • (-lm)) + 2 • rescale α (-lm)) := by
    rw [mvExp_add hna0 hb0, hb, h1, ← ha, ← mul_assoc, mvExp_neg ha0, one_mul]

  set t : ℂ := (((2 * (n + 1) : ℕ) : ℂ)) * (s / 2) - 2 * (α ^ 2 * (s / 2)) with ht
  set F0 : PowerSeries ℂ := (2 * (n + 1)) • D - 2 • rescale α D with hF0
  have h3 : -((2 * (n + 1)) • (-lm)) + 2 • rescale α (-lm) = F0 + C t * X ^ 2 := by
    rw [hF0, ht, hlmD]
    simp only [map_neg, map_add, map_mul, map_pow, rescale_X, rescale_C', nsmul_eq_mul, map_sub, map_natCast]
    push_cast
    rw [show (C (2 : ℂ) : PowerSeries ℂ) = 2 from map_ofNat C 2]
    ring
  have hF00 : constantCoeff F0 = 0 := by
    rw [hF0, map_sub, map_nsmul, map_nsmul, hD0, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      coeff_zero_eq_constantCoeff_apply, hD0]
    simp
  have hG0 : constantCoeff (C t * X ^ 2 : PowerSeries ℂ) = 0 := by simp
  have hnF0 : constantCoeff (-F0) = 0 := by rw [map_neg, hF00, neg_zero]
  have h4 : Pi * mvExp (-F0) = mvExp (C t * X ^ 2) := by
    rw [h2, h3, mvExp_add hF00 hG0, mul_comm (mvExp F0), mul_assoc, mvExp_mul_neg hF00, mul_one]

  have hw : ∀ x, Formalism.L2.Th1.C.wpShift e x = (1 + X ^ 2 * e) - C x * X ^ 2 := by
    intro x; unfold Formalism.L2.Th1.C.wpShift; ring
  obtain ⟨q, hq⟩ := prod_expand (1 + X ^ 2 * e) (X ^ 2) Finset.univ c
  rw [Finset.card_univ, ← hn] at hq
  have hPi' : Pi = ∑ i ∈ Finset.range (n + 1), C (q i) * (X ^ 2) ^ i * (1 + X ^ 2 * e) ^ (n - i) := by
    rw [hPi, ← hq]; simp only [hw]
  set B : ℕ → PowerSeries ℂ := fun i => (1 + X ^ 2 * e) ^ (n - i) * mvExp (-F0) with hB
  have h5 : mvExp (C t * X ^ 2) = ∑ i ∈ Finset.range (n + 1), C (q i) * (X ^ (2 * i) * B i) := by
    rw [← h4, hPi', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, pow_mul]; ring

  have hDq : InQ D := by rw [hD]; exact inQ_dblInt he
  have hF0q : InQ F0 := by rw [hF0]; exact inQ_sub (inQ_nsmul hDq _) (inQ_nsmul (inQ_rescale hDq hα) 2)
  have hAq : InQ (1 + X ^ 2 * e) := inQ_add inQ_one (inQ_mul (inQ_pow inQ_X 2) he)
  have hBq : ∀ i, InQ (B i) := fun i => inQ_mul (inQ_pow hAq _) (inQ_mvExp (inQ_neg hF0q) hnF0)
  have hB0 : ∀ i, coeff (2 * 0) (B i) = 1 := by
    intro i
    rw [mul_zero, coeff_zero_eq_constantCoeff_apply, hB]
    simp only [map_mul, map_pow, map_add, map_one, constantCoeff_X]
    have : constantCoeff (mvExp (-F0) : PowerSeries ℂ) = 1 := constantCoeff_mvExp hnF0
    rw [this]; simp
  have htri : t ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
    refine tri_alg n (fun i k => coeff (2 * k) (B i)) (fun i k => hBq i _) hB0 q t ?_
    intro k _
    rw [← coeff_mvExp_gauss t k, h5, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, coeff_X_pow_mul']
    congr 1
    by_cases hik : i ≤ k
    · rw [if_pos (by omega), if_pos hik, show 2 * k - 2 * i = 2 * (k - i) by omega]
    · rw [if_neg (by omega), if_neg hik]
  have e : (((Fintype.card ι + 1 : ℕ) : ℂ) - α ^ 2) * s = t := by
    rw [ht, ← hn]; push_cast; ring
  rw [e]; exact htri
end Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives
