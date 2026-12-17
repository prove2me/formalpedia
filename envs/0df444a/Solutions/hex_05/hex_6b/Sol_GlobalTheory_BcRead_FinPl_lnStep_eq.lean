-- Prove2me | solution 1 for GlobalTheory.BcRead.FinPl.lnStep_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:57:28.430313+00:00
-- url     : https://prove2.me/submissions/8954ec20-26f1-458c-801a-e7263fc1168c

import Mathlib
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_c5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseAt
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_64.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameComposeRingHomBaseChange
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagLocallyAdaptedAffineFrame
import Definitions.hex_53.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelCarriesSameFlagsSpecialiseValuationRing
import Definitions.hex_c5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrNormOfTri
import Theorems.hex_de.hex_a8.Thm_P2M_GlobalTheory_BcRead_FinPl_sp_comp__96b3a46e70b0
import Theorems.hex_89.hex_3a.Thm_GlobalTheory_BcRead_FinPl_le_pre
import Theorems.hex_a1.hex_0e.Thm_GlobalTheory_BcRead_FinPl_lnStep_padic
import Theorems.hex_fa.hex_06.Thm_GlobalTheory_BcRead_FinPl_symLog_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_f7.hex_bd.Thm_GlobalTheory_FamRep_spMap_inj
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_47.hex_66.Thm_GlobalTheory_KS_KerZero_spMap_inj
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_LevelGroup_spMap_inj
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_6c.hex_5f.Thm_GlobalTheory_Reg_CellChart_spMap_inj
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_41.hex_5e.Thm_GlobalTheory_ShFam_EigLoc_spMap_inj
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6d.hex_f2.Thm_GlobalTheory_ShFam_Pad_ioOf_spec
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_f3.hex_23.Thm_GlobalTheory_VarFlagSpec_eq_spMap_of_comp
import Theorems.hex_72.hex_22.Thm_GlobalTheory_VarFlagSpec_genericPt_genStr
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_23.hex_2f.Thm_GlobalTheory_ZM_CoordChart_spMap_inj
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_ZM_DenseFib_spMap_inj
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_inj
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcRead GlobalTheory.BcRead.FinPl
open GlobalTheory.ShFam.Pad.Guard
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
variable {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (C : FlagCpt Z e)
namespace GlobalTheory.BcRead.FinPl
theorem _root_.solution {Bs Bg Y₀ G : Scheme.{0}} [IsIntegral G] {jB : Bg ⟶ Bs} {πB : Bg ⟶ gen Z} {M : Bs.Modules} {m : ℕ}
    {τ : E →+* ℂ} (hr : m = Dw.mult τ) (b : Bool) {u : FrAssign Z M m jB} (hu : IsLieFrames Z e jB πB M m τ (!b) u)
    {kind : ℕ → Bool} (hl : IsLieLat Z e jB πB M m τ kind (fun _ => True) u) {π₀ : Y₀ ⟶ Bs} {j : G ⟶ Y₀}
    {πG : G ⟶ C.Y.X} {φ : C.Y.Fn →+* G.functionField}
    (φs : G.fromSpecStalk (genericPoint G) ≫ πG = spMap φ ≫ C.Y.X.fromSpecStalk (genericPoint C.Y.X)) {jG : G ⟶ Bg}
    (h₁ : jG ≫ jB = j ≫ π₀) (h₂ : jG ≫ πB = πG ≫ C.π) {V : Bs.Opens} {f : Fin m → Γ(M, V)} (hf : VB.IsFrame f)
    {W : Y₀.Opens} (hWV : W ≤ π₀ ⁻¹ᵁ V) (A : Matrix (Fin m) (Fin m) Γ(Y₀, W)) (hA : IsUnit A.det)
    (r : Fin m → G.functionFieldˣ) (hx : ⊤ ≤ (FlagCov.genPt G ≫ j) ⁻¹ᵁ W)
    (hxV : ⊤ ≤ ((FlagCov.genPt G ≫ jG) ≫ jB) ⁻¹ᵁ V)
    (h : ∀ i : Fin m,
      let aG : Fin m → G.functionField := fun c => TangentOrigin.evalPt (FlagCov.genPt G ≫ j) W hx (A c i)
      let uu := u V f hf G.functionField (FlagCov.genPt G ≫ jG) hxV
      let v : Fin (Dw.mult τ) → (Sp (DualNumber G.functionField) ⟶ Z.t.G.left) :=
        fun k => spMap (Formalism.L2.Pj.dualMap φ) ≫ C.f0.v τ k
      let x := FlagCov.genPt G ≫ jG ≫ πB ≫ genι Z
      cond b
        (∃ (w : Sp (DualNumber G.functionField) ⟶ Z.t.G.left) (cf : Fin (Dw.mult τ) → G.functionField),
          IsCombAtG Z.t x uu aG w ∧ IsCombAtG Z.t x v cf w ∧
            cf (Fin.cast hr i) = ((r i)⁻¹ : G.functionFieldˣ) ∧ ∀ k, Fin.cast hr i < k → cf k = 0)
        (∀ (k : Fin (Dw.mult τ)) (d : Fin m → G.functionField), IsCombAtG Z.t x uu d (v k) →
          ((k : ℕ) + i + 1 < m → ∑ b, aG b * d b = 0) ∧
          ((k : ℕ) + i + 1 = m → ∑ b, aG b * d b = ((r i)⁻¹ : G.functionFieldˣ))))
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hp : (resP v).Prime) (ε : Ext v)
    (z : Sp (AlgebraicClosure F) ⟶ G) (hz : (z ≫ πG) ≫ C.Y.str = spMap (algebraMap F (AlgebraicClosure F)))
    (yt : Sp ε.O ⟶ Y₀) (hyt : spMap ε.O.subtype ≫ yt = z ≫ j) (hW : ⊤ ≤ yt ⁻¹ᵁ W) (k : Fin m) :
    (∀ a : C.Y.X.presheaf.stalk (below (z ≫ πG)), ∃ a' : G.presheaf.stalk (below z),
      algebraMap _ G.functionField a' = φ (algebraMap _ C.Y.X.functionField a) ∧
        (Scheme.stalkClosedPointTo z).hom a' = (Scheme.stalkClosedPointTo (z ≫ πG)).hom a) ∧
    ∃ n : (G.presheaf.stalk (below z))ˣ, algebraMap _ G.functionField n.1 =
        φ ((C.gr_spec (below (z ≫ πG))).choose_spec.choose_spec.choose τ (Fin.cast hr k) : C.Y.Fnˣ) *
          (cond b (r k)⁻¹ (r k.rev) : G.functionFieldˣ) ∧
      haveI := Fact.mk hp
      LineNorm.symLog C kind (.inl (τ, k)) v ε ⟨z ≫ πG, hz⟩ = (-Real.log (ε.w (resP v)) / Real.log (resP v)) *
        -Real.log ‖ioOf (resP v) ε ((Scheme.stalkClosedPointTo z).hom n.1)‖ := by
  obtain ⟨hT, -⟩ := (C.gr_spec (below (z ≫ πG))).choose_spec.choose_spec.choose_spec
  obtain ⟨σ, a₃⟩ : ∃ σ : C.Y.X.presheaf.stalk (below (z ≫ πG)) →+* G.presheaf.stalk (below z),
      spMap σ ≫ stalkPt C.Y (below (z ≫ πG)) = G.fromSpecStalk (below z) ≫ πG :=
    ⟨(πG.stalkMap (below z)).hom, Scheme.SpecMap_stalkMap_fromSpecStalk πG⟩
  have a₁ : spMap (Scheme.stalkClosedPointTo z).hom ≫ G.fromSpecStalk (below z) = z :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := .of _) z
  have a₂ : spMap (algebraMap (G.presheaf.stalk (below z)) G.functionField) ≫ G.fromSpecStalk (below z) =
      FlagCov.genPt G :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes (below z))
  have a₄ : spMap (algebraMap (C.Y.X.presheaf.stalk (below (z ≫ πG))) C.Y.X.functionField) ≫
      stalkPt C.Y (below (z ≫ πG)) = genericPt C.Y :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes _)
  have a₅ : spMap (Scheme.stalkClosedPointTo (z ≫ πG)).hom ≫ stalkPt C.Y (below (z ≫ πG)) = z ≫ πG :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := .of _) (z ≫ πG)
  have : Mono (stalkPt C.Y (below (z ≫ πG))) := inferInstanceAs (Mono (C.Y.X.fromSpecStalk _))
  have b₁ : (Scheme.stalkClosedPointTo z).hom.comp σ = (Scheme.stalkClosedPointTo (z ≫ πG)).hom :=
    EigLoc.spMap_inj ((cancel_mono (stalkPt C.Y (below (z ≫ πG)))).1
      ((sp_comp' _ _ _).symm.trans <| (congrArg (_ ≫ ·) a₃).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ πG) a₁).trans a₅.symm))
  have b₂ : (algebraMap (G.presheaf.stalk (below z)) G.functionField).comp σ =
      φ.comp (algebraMap (C.Y.X.presheaf.stalk (below (z ≫ πG))) C.Y.X.functionField) :=
    EigLoc.spMap_inj ((cancel_mono (stalkPt C.Y (below (z ≫ πG)))).1
      ((sp_comp' _ _ _).symm.trans <| (congrArg (_ ≫ ·) a₃).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ πG) a₂).trans <| φs.trans <| (congrArg (_ ≫ ·) a₄.symm).trans (sp_comp' _ _ _)))
  refine ⟨fun a => ⟨σ a, RingHom.congr_fun b₂ a, RingHom.congr_fun b₁ a⟩, ?_⟩
  have c₁ : stalkPt C.Y (below (z ≫ πG)) ≫ C.π ≫ genStr Z = spMap (C.gr_spec (below (z ≫ πG))).choose :=
    VarFlagSpec.eq_spMap_of_comp (IsFractionRing.injective _ C.Y.X.functionField)
      ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) a₄).trans <| (VarFlagSpec.genericPt_genStr C).trans <|
        congrArg spMap hT.2.1)
  have hzW : ⊤ ≤ (z ≫ j) ⁻¹ᵁ W := hyt ▸ fun q _ => hW (Set.mem_univ (spMap ε.O.subtype q))
  have hsW : ⊤ ≤ (G.fromSpecStalk (below z) ≫ j) ⁻¹ᵁ W := le_pre (R := G.presheaf.stalk (below z)) _ _
    ((congrArg (fun q => j q ∈ W) Scheme.fromSpecStalk_closedPoint).mpr
      (hzW (Set.mem_univ (IsLocalRing.closedPoint _))))
  have hzV : ⊤ ≤ ((z ≫ jG) ≫ jB) ⁻¹ᵁ V := by
    rw [Category.assoc, h₁, ← Category.assoc]
    exact fun q _ => hWV (hzW (Set.mem_univ q))
  obtain ⟨hp', hio, -⟩ := ioOf_spec F v ε
  obtain rfl : hp = hp' := rfl
  have hΛ := hl v trivial hp ε (z ≫ jG) (yt ≫ π₀) (by
      rw [Category.assoc, reassoc_of% h₂, C.π_str, ← hz, Category.assoc])
    (by rw [reassoc_of% hyt, Category.assoc, h₁]) V f hf (fun q _ => hWV (hW (Set.mem_univ q))) hzV
  obtain ⟨n, k₁, k₂⟩ := lnStep_padic C hr b hu h₁ h₂ hf hWV A hA r hx hxV h ε z hz yt hyt hW k
    (IsFractionRing.injective (G.presheaf.stalk (below z)) G.functionField) _ hT a₁ a₂ a₃ a₄ b₁ b₂ c₁ hsW
    (Fact.mk hp) _ hzV hΛ hio _ (fun _ => RingHom.comp_apply _ _ _)
  exact ⟨n, k₁, (symLog_eq C hp ε _ kind _).trans (congrArg _ k₂)⟩
end GlobalTheory.BcRead.FinPl
