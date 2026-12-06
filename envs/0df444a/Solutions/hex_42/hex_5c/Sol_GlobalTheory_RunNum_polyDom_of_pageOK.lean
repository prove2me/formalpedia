-- Prove2me | solution 1 for GlobalTheory.RunNum.polyDom_of_pageOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:52.174656+00:00
-- url     : https://prove2.me/submissions/95f44f70-e747-4b3f-b4f9-e1155fde94b9

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_38.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageBoundPolynomialDomination
import Theorems.hex_d9.hex_6e.Thm_GlobalTheory_RunNum_dim_pos
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_RunNum_ppv_two
import Theorems.hex_10.hex_45.Thm_GlobalTheory_RunNum_ppv_three
import Theorems.hex_56.hex_87.Thm_GlobalTheory_RunNum_ppv_four
import Theorems.hex_b2.hex_74.Thm_GlobalTheory_RunNum_ppv_ge
import Theorems.hex_1f.hex_f9.Thm_GlobalTheory_RunNum_PO_nonneg
import Theorems.hex_b9.hex_8f.Thm_GlobalTheory_RunNum_one_le_size
import Theorems.hex_2e.hex_61.Thm_GlobalTheory_RunNum_log_size_le
import Theorems.hex_82.hex_11.Thm_GlobalTheory_RunNum_obound_of_opo
import Theorems.hex_c6.hex_da.Thm_GlobalTheory_RunNum_Gc_le
import Theorems.hex_12.hex_3d.Thm_GlobalTheory_RunNum_runBaseConstant_two_bounds
import Theorems.hex_b0.hex_99.Thm_GlobalTheory_RunNum_thetaGeneratorArchLowerConst_le
import Theorems.hex_1e.hex_b7.Thm_GlobalTheory_RunNum_lamR_le
import Theorems.hex_98.hex_56.Thm_GlobalTheory_RunNum_runIndexConstant_le_zBase_sq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e9.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Pm_Zpow_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunNum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm Formalism.BasicNotions.LevelStarExponents
variable {D : D7}
namespace GlobalTheory.RunNum
theorem _root_.solution : ∀ (CL : ℝ) (Cq : ℝ → ℝ → ℝ), 0 < CL → ∃ Z₀ : ℝ → ℝ → ℝ, ∀ (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) (j : ℕ) (X : PJ D B P j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ), InR D j → PageOK large₂ X H C2 A2 CT ka wL wF Tn nP nW h0 → Z₀ H.CA H.CK ≤ zBase large₂ → PageGq large₂ (gcR large₂ B) 1 4 ∧ PolyDom (j := j) D B large₂ (kR CL) H C2 A2 7 1 4 (Cq H.CA H.CK) 4 (gcR large₂ B) (phR large₂ B CL wL) (prwR large₂) (WeightFamilies.PPv D large₂ 200000 2) (pdR large₂ ka) ka := by
  intro CL Cq hCL
  refine ⟨fun a b => CL + |b| + |Cq a b|, ?_⟩
  intro D B P j X large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hj hP hZ0
  beta_reduce at hZ0
  obtain ⟨hA, hS, -, -, -⟩ := hP.hyp
  obtain ⟨Q, -⟩ := hP.page
  obtain ⟨t1, -, t3, t4, t5, t6⟩ := hP.tie
  obtain ⟨-, -, -, -, hg, -, -, hp1, hp2, -⟩ := hA
  obtain ⟨-, -, -, -, -, -, -, hka, -, -, -, hnW, -, -, hL, -, hwL, hT, -, -, -, -, -, -, hO, hDom⟩ := hS
  rw [t1] at hDom
  obtain ⟨d1, d2, -, -, -, -, -, -, d9, -⟩ := hDom
  have eZ : Zb D large₂ = zBase large₂ := rfl
  rw [eZ] at d2 d9
  have hZ := one_le_Z large₂
  have hLZ := L_le_Z large₂
  have hL1 := one_le_L large₂
  have hC2 : C2 ≤ zBase large₂ := (le_self_pow₀ (by linarith) (by norm_num)).trans d2
  have hbig : 10 ^ 9 ≤ zBase large₂ := by
    refine le_trans ?_ d2
    calc (10 : ℝ) ^ 9 ≤ 1000 ^ 20 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) d1 20
  have hb := abs_nonneg H.CK
  have hq := abs_nonneg (Cq H.CA H.CK)
  have hCK : H.CK ≤ zBase large₂ := (le_abs_self _).trans (by linarith)
  have hCq : Cq H.CA H.CK ≤ zBase large₂ := (le_abs_self _).trans (by linarith)
  have hCLZ : CL ≤ zBase large₂ := by linarith
  have hn : (wL.n : ℝ) ≤ zBase large₂ ^ 5 := by
    rw [hL.1]
    calc _ ≤ C2 * zBase large₂ ^ 4 := hnW.trans d9
      _ ≤ zBase large₂ * zBase large₂ ^ 4 := mul_le_mul_of_nonneg_right hC2 (by positivity)
      _ = _ := by ring
  have hsk := log_size_le large₂ ka hCK hka
  have hsk0 : 0 ≤ Real.log ka.size := Real.log_nonneg (one_le_size ka)
  have hsL : Real.log wL.size ≤ 3 * zBase large₂ := by
    refine log_size_le large₂ wL hCK (hwL.trans (div_le_self ?_ ?_))
    · linarith [one_le_size ka]
    · exact_mod_cast hT
  have step : ∀ n : ℕ, 10 ^ 9 * zBase large₂ ^ n ≤ zBase large₂ ^ (n + 1) := fun n => by
    rw [pow_succ' (zBase large₂) n]
    exact mul_le_mul_of_nonneg_right hbig (by positivity)
  have z0 : 1 ≤ zBase large₂ ^ 2 := one_le_pow₀ hZ
  have z1 : zBase large₂ ≤ zBase large₂ ^ 2 := by simpa using Zpow_le large₂ (a := 1) (n := 2) (by norm_num)
  have z2 := Zpow_le large₂ (a := 2) (n := 4) (by norm_num)
  have z3 := Zpow_le large₂ (a := 3) (n := 4) (by norm_num)
  have z4 := Zpow_le large₂ (a := 4) (n := 5) (by norm_num)
  have z5 := Zpow_le large₂ (a := 5) (n := 7) (by norm_num)
  have z7 := Zpow_le large₂ (a := 7) (n := 10) (by norm_num)
  have z11 := Zpow_le large₂ (a := 11) (n := 12) (by norm_num)
  have s2 : 10 ^ 9 * zBase large₂ ^ 2 ≤ zBase large₂ ^ 3 := step 2
  have s10 : 10 ^ 9 * zBase large₂ ^ 10 ≤ zBase large₂ ^ 11 := step 10
  have hPP := ppv_ge large₂ d1 t6
  have hG1 : 1 ≤ gcR large₂ B := le_max_left _ _
  have hG : gcR large₂ B ≤ 2000 * zBase large₂ ^ 2 :=
    max_le (by linarith) (max_le (Gc_le Q B hO hg _ hp1) (Gc_le Q B hO hg _ hp2))
  have hPO := PO_le large₂
  have hPO0 := PO_nonneg large₂
  have hw1 : 1 ≤ prwR large₂ := by unfold prwR; linarith
  have hw : prwR large₂ ≤ 256 * zBase large₂ ^ 2 := by unfold prwR; linarith
  obtain ⟨hp0, hp⟩ := runBaseConstant_two_bounds Q hCL.le hCLZ
  have hlam := lamR_le Q hj wL hCL.le hCLZ hg hn hsL
  have hlam1 : 1 ≤ lamR large₂ CL wL := le_max_left _ _
  have hp14 := thetaGeneratorArchLowerConst_le large₂ wL hn
  have hp141 : 1 ≤ p14R wL := le_max_left _ _
  have hPN : max 1 (PN D large₂) ≤ 27 * zBase large₂ ^ 2 := by
    refine max_le (by linarith) ?_
    unfold PN; linarith [lamStar_le Q hg]
  have hPN1 : 1 ≤ max 1 (PN D large₂) := le_max_left _ _
  have hI : max 1 (PI4 D j (1009 * Zb D large₂) (81 * Zb D large₂ ^ 2)) ≤ 6000 * zBase large₂ ^ 2 :=
    max_le (by linarith) (runIndexConstant_le_zBase_sq Q j hg)
  have hI1 : 1 ≤ max 1 (PI4 D j (1009 * Zb D large₂) (81 * Zb D large₂ ^ 2)) := le_max_left _ _
  have hH : phR large₂ B CL wL ≤ 5000000 * zBase large₂ ^ 10 := by unfold phR; linarith
  have hH1 : prwR large₂ ≤ phR large₂ B CL wL := by unfold phR; linarith
  have hd : pdR large₂ ka ≤ 4164 * zBase large₂ ^ 4 := by
    unfold pdR
    rw [ppv_three]
    calc _ ≤ 1041 * zBase large₂ ^ 3 * (4 * zBase large₂) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hm : WeightFamilies.PP0v D large₂ CL 2 * (1 + Real.log ka.size) ≤ 3600 * zBase large₂ ^ 4 := by
    calc _ ≤ 900 * zBase large₂ ^ 3 * (4 * zBase large₂) := mul_le_mul hp (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have hQ : WeightFamilies.PPv D large₂ (Cq H.CA H.CK) 4 ≤ zBase large₂ ^ 5 := by
    rw [ppv_four]
    calc _ ≤ zBase large₂ * zBase large₂ ^ 4 := mul_le_mul_of_nonneg_right hCq (by positivity)
      _ = _ := by ring
  have hPP2 : 2 ≤ WeightFamilies.PPv D large₂ C2 A2 := by linarith
  have hsq : WeightFamilies.PPv D large₂ C2 A2 ≤ WeightFamilies.PPv D large₂ C2 A2 ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hsqD : WeightFamilies.PPv D large₂ C2 A2 ^ 2 ≤ WeightFamilies.PPv D large₂ C2 A2 ^ 2 * (WeightFamilies.dimY D j : ℝ) :=
    le_mul_of_one_le_right (by positivity) (dim_pos D j)
  have e1 : (kR CL).CL = CL := rfl
  have e2 : (kR CL).AL = 2 := rfl
  have e3 : (kR CL).CRm = 7 := rfl
  refine ⟨?_, ?_⟩
  · unfold PageGq
    rw [ppv_four]; linarith
  · unfold PolyDom
    rw [e1, e2, e3, t3, t4, t5, ppv_two]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith, hp0, obound_of_opo large₂ B hO (by linarith), le_rfl, ?_,
      by linarith, hP.ck, by linarith, by linarith, by linarith, by linarith, by linarith, hH1, by linarith, by linarith⟩
    unfold WeightFamilies.RRv
    have hr := one_le_rdE D
    have e7 : D.host.rdE ^ (7 : ℝ) = D.host.rdE ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast D.host.rdE 7
    rw [e7, ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ hr (by norm_num)
end GlobalTheory.RunNum
