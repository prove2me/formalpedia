-- Prove2me | Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:05:15.028017+00:00
-- url     : https://prove2.me/theorems/db5bcb7b-deec-5be3-9c47-1816036c83e5
-- title:
--   Act Mat Apply
-- statement:
--   Definitions and structural lemmas for Act Mat Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActMatApply.lean

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_04.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AddCoeff_reindex
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_PolFan_IsCone_reindex
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_d3.hex_48.Thm_GlobalTheory_PolFan_IsStrict_reindex
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_comp
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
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
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_8f.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticOffDiagonalBounds_coord
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.GroupBplus (AffOp IsPropG TorsionMap Tors)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.OmegaHT (crd ToOpen)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate piMap)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
namespace GlobalTheory.ChainPts.SysB
section Ring
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {GG : PDivGroup p A}
def polBC (pol : GG ≅ GG.dual) (R : Type) [CommRing R] [Algebra A R] : GG.baseChange R ⟶ (GG.baseChange R).dual :=
  PDivGroup.baseChangeMap R pol.hom ≫ (dualBaseChange R GG).inv
def IsLevels {M : Type} [AddCommGroup M] [Module A M] (c : M →ₗ[A] GG.omega) : Prop :=
  (∀ n, Function.Surjective fun w => (c w).1 n) ∧ ∀ n w, (c w).1 n = 0 ↔ ∃ w', w = (p : A) ^ n • w'
def IsChainOf (D : PrismData p) (pol : GG ≅ GG.dual) {ε : (PDivGroup.mu p A).Tate} (c : ConstTate ε GG) {h o : ℕ}
    (e : GG.height = h) {π : A} {γ : ℕ → A} {Lie Om : Type} [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om]
    (cω : Om →ₗ[A] GG.omega) (pr : Lie →ₗ[A] Module.Dual A Om) (C : RChain p A h o π γ Lie Om) : Prop :=
  ¬ IsUnit (p : A) → ∃ (S : CycPerfd p) (_ : Algebra A S.R) (ec : AdicCompletion (Ideal.span {(p : A)}) A ≃+* S.R)
    (_ : ∀ a, ec (algebraMap A _ a) = algebraMap A S.R a) (hε : ∀ n, muRoot (eps S) n = algebraMap A S.R (muRoot ε n))
    (eL : S.R ⊗[A] Lie ≃ₗ[S.R] (GG.baseChange S.R).Lie) (eO : S.R ⊗[A] Om ≃ₗ[S.R] (GG.baseChange S.R).dual.omega),
    (∀ y w, eL (1 ⊗ₜ y) ((GG.toBase S.R).omega (cω w)) = algebraMap A S.R (pr y w)) ∧
    (∀ w, omegaMap _ _ (polBC pol S.R) (eO (1 ⊗ₜ w)) = (GG.toBase S.R).omega (cω w)) ∧
    IsOf D (c.baseChange S.R hε) e (fun y => eL (1 ⊗ₜ y)) (fun w => eO (1 ⊗ₜ w)) C
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
def ct {t : SAB H (Sp A)} {act : PDivGroup.Action (𝓞 E) GG} {pol : GG ≅ GG.dual} {θ : TorsionMap t.G GG}
    {ε : (PDivGroup.mu p A).Tate} {τ : Dw.La →+ GG.Tate} (hP : IsPropG Dw t GG act pol θ ε τ) {n : ℕ} (e : GG.height = n)
    (b : Module.Basis (Fin n) ℤ Dw.La) : ConstTate ε GG :=
  hP.constTate (b.reindex (finCongr e.symm))
def actMat {n : ℕ} (b : Module.Basis (Fin n) ℤ Dw.La) : 𝓞 E →+* Matrix (Fin n) (Fin n) ℤ :=
  (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp (Module.toModuleEnd ℤ Dw.La)
def IsDlog {ε : (PDivGroup.mu p A).Tate} (c : ConstTate ε GG) {n : ℕ} (e : GG.height = n) {M : Type} [AddCommGroup M]
    [Module A M] (cω : M →ₗ[A] GG.omega) (η : Fin n → M) : Prop :=
  ∀ j, (cω (η j)).1 1 = (dlog GG (c.t' (Fin.cast e.symm j))).1 1
end Ring
section Form
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
def FormLink (Z : LocM.Mdl Y i₀) {X : Scheme.{0}} [IsIntegral X] (h : X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw)
    {F : X.Modules} {s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)} (hs : ∀ a, GlobalTheory.VB.IsFrame (s a)) (U : AffOp X)
    {t : SAB H (Sp U.Bp)} (φt : t.G.left ⟶ (Y Z.i).t.G.left)
    (lam : U.Bp ⊗[Γ(X, U.1)] Γ(F, U.1) →ₗ[U.Bp] Pdiv.omega t.G) : Prop :=
  ∀ (σ : Γ(F, U.1)) (v : Pdiv.LieG t.G) (k : Type) [Field k] (κ : U.Bp →+* k) (a : Fin Z.m) (φ : Γ(Z.X, (Z.U a).1) →+* k),
    spMap φ ≫ Z.chart a = spMap κ ≫ U.toX ≫ h → ∀ cf : Fin r → k,
      IsCombAtG (Y Z.i).t (spMap κ ≫ U.toX ≫ h ≫ Z.π) (fun i => (Z.fr a).bc φ (x i).1 (x i).2) cf
        (spMap (dualMap κ) ≫ v.1.left ≫ φt) →
      κ ((lam (1 ⊗ₜ σ)).1 v) = ∑ i, cf i * valF (spMap κ ≫ U.toX) _ (crd (hs a) σ i)
end Form
def RingExSt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
    [IsAlgClosed K] [CharZero K] [Algebra A K] [IsFractionRing A K] (GG : PDivGroup p A) (pol : GG ≅ GG.dual)
    (ε : (PDivGroup.mu p A).Tate) (c : ConstTate ε GG) (h o : ℕ) (e : GG.height = h) (π : A) (γ : ℕ → A) (Lie Om : Type)
    [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] [Module.Finite A Lie] [Module.Projective A Lie]
    [Module.Finite A Om] [Module.Projective A Om] (cω : Om →ₗ[A] GG.omega) (pr : Lie →ₗ[A] Module.Dual A Om),
    (∀ n, IsPrimitiveRoot (muRoot ε n) (p ^ n)) → IsLevels cω → Function.Bijective pr → π = muRoot ε 1 - 1 →
    (∀ k ≤ o, γ k = ∑ i ∈ Finset.range p, muRoot ε (k + 2) ^ i) →
    ∃ C : RChain p A h o π γ Lie Om, IsChainOf D pol c e cω pr C
def RingResSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (D : PrismData p)
    (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] (t : SAB H (Sp A)) (GG : PDivGroup p A)
    (act : PDivGroup.Action (𝓞 E) GG) (pol : GG ≅ GG.dual) (θ : TorsionMap t.G GG) (ε : (PDivGroup.mu p A).Tate)
    (τ : Dw.La →+ GG.Tate) (hP : IsPropG Dw t GG act pol θ ε τ) (t' : SAB H (Sp A')) (GG' : PDivGroup p A')
    (act' : PDivGroup.Action (𝓞 E) GG') (pol' : GG' ≅ GG'.dual) (θ' : TorsionMap t'.G GG') (ε' : (PDivGroup.mu p A').Tate)
    (τ' : Dw.La →+ GG'.Tate) (hP' : IsPropG Dw t' GG' act' pol' θ' ε' τ') (n o : ℕ) (e : GG.height = n) (e' : GG'.height = n)
    (b : Module.Basis (Fin n) ℤ Dw.La) (π : A) (γ : ℕ → A) (π' : A') (γ' : ℕ → A') (Lie Om Lie' Om' : Type)
    [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] [AddCommGroup Lie'] [Module A' Lie'] [AddCommGroup Om']
    [Module A' Om'] (cω : Om →ₗ[A] GG.omega) (pr : Lie →ₗ[A] Module.Dual A Om) (cω' : Om' →ₗ[A'] GG'.omega)
    (pr' : Lie' →ₗ[A'] Module.Dual A' Om') (C : RChain p A n o π γ Lie Om) (C' : RChain p A' n o π' γ' Lie' Om')
    (f : GG' ≅ GG.baseChange A') (l : Lie → Lie') (m : Om → Om'),
    IsChainOf D pol (ct hP e b) e cω pr C → IsChainOf D pol' (ct hP' e' b) e' cω' pr' C' →
    (∀ k, muRoot ε' k = algebraMap A A' (muRoot ε k)) →
    pol'.hom ≫ dualHom _ _ f.inv ≫ (dualBaseChange A' GG).hom = f.hom ≫ PDivGroup.baseChangeMap A' pol.hom →
    (∀ x, tateMap _ _ A' f.hom (τ' x) = bcTate A' (τ x)) →
    (∀ w, cω' (m w) = omegaMap _ _ f.hom ((GG.toBase A').omega (cω w))) →
    (∀ y w, pr' (l y) (m w) = algebraMap A A' (pr y w)) → π ∣ (p : A) → π' = algebraMap A A' π →
    (∀ k, C'.L k = Submodule.span A' (piMap (algebraMap A A') (Fin n) '' (C.L k : Set (Fin n → A)))) ∧
      C.Map C' (algebraMap A A') 1 l m
def RingActSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (D : PrismData p)
    (A : Type) [CommRing A] (t : SAB H (Sp A)) (GG : PDivGroup p A)
    (act : PDivGroup.Action (𝓞 E) GG) (pol : GG ≅ GG.dual) (θ : TorsionMap t.G GG) (ε : (PDivGroup.mu p A).Tate)
    (τ : Dw.La →+ GG.Tate) (hP : IsPropG Dw t GG act pol θ ε τ) (n o : ℕ) (e : GG.height = n)
    (b : Module.Basis (Fin n) ℤ Dw.La) (π : A) (γ : ℕ → A) (Lie Om : Type)
    [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] (cω : Om →ₗ[A] GG.omega)
    (pr : Lie →ₗ[A] Module.Dual A Om) (C : RChain p A n o π γ Lie Om) (a : 𝓞 E) (l : Lie → Lie) (m m' : Om → Om),
    IsChainOf D pol (ct hP e b) e cω pr C →
    (∀ w, cω (m w) = omegaMap GG GG (act (H.bar a)) (cω w)) → (∀ w, cω (m' w) = omegaMap GG GG (act a) (cω w)) →
    (∀ y w, pr (l y) w = pr y (m' w)) → π ∣ (p : A) → C.Map C (RingHom.id A) (actMat b a) l m
def RingJSt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (A : Type) [CommRing A] (GG : PDivGroup p A) (pol : GG ≅ GG.dual)
    (ε : (PDivGroup.mu p A).Tate) (c : ConstTate ε GG) (n o : ℕ) (e : GG.height = n) (π : A) (γ : ℕ → A) (Lie Om : Type)
    [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] (cω : Om →ₗ[A] GG.omega)
    (pr : Lie →ₗ[A] Module.Dual A Om) (C : RChain p A n o π γ Lie Om) (η : Fin n → Om),
    IsChainOf D pol c e cω pr C → IsLevels cω → IsDlog c e cω η → π ∣ (p : A) →
    ∀ (y : Lie) (x : C.L 0), C.j y = Submodule.Quotient.mk x ↔ ∀ j, π ∣ x.1 j - pr y (η j)
def RingRSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (D : PrismData p)
    (A : Type) [CommRing A] (t : SAB H (Sp A)) (GG : PDivGroup p A)
    (act : PDivGroup.Action (𝓞 E) GG) (pol : GG ≅ GG.dual) (θ : TorsionMap t.G GG) (ε : (PDivGroup.mu p A).Tate)
    (τ : Dw.La →+ GG.Tate) (hP : IsPropG Dw t GG act pol θ ε τ) (n o : ℕ) (e : GG.height = n)
    (b : Module.Basis (Fin n) ℤ Dw.La) (π : A) (γ : ℕ → A) (Lie Om : Type)
    [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] [Module.Finite A Om] [Module.Projective A Om]
    (cω : Om →ₗ[A] GG.omega) (pr : Lie →ₗ[A] Module.Dual A Om) (C : RChain p A n o π γ Lie Om) (η : Fin n → Om),
    IsChainOf D pol (ct hP e b) e cω pr C → IsLevels cω → IsDlog (ct hP e b) e cω η → π ∣ (p : A) →
    ∀ w : Om, C.ρ w = 0 ↔ w ∈ Submodule.span A (Set.range η) ⊔ (p : A) • (⊤ : Submodule A Om)
def KerRSt : Prop :=
  ∀ (p : ℕ) (A : Type) [CommRing A] (n o : ℕ) (π : A) (γ : ℕ → A) (Lie Om : Type) [AddCommGroup Lie] [Module A Lie]
    [AddCommGroup Om] [Module A Om] (C : RChain p A n o π γ Lie Om) (R : Type) [CommRing R] [IsDomain R] (φ : A →+* R),
    φ π ≠ 0 → ∀ (r : ℕ) (f : Module.Basis (Fin r) A Om),
      C.kerR φ f = (Submodule.span R {v : Fin r → R | ∃ w, C.ρ w = 0 ∧ v = fun l => φ (f.repr w l)} : Set (Fin r → R))
def OmegaResSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (p : ℕ) [Fact p.Prime] (X : Scheme.{0}) (tX : SAB H X)
    (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] (x : Sp A ⟶ X) (t : SAB H (Sp A)) (t' : SAB H (Sp A'))
    (φ : t.G.left ⟶ tX.G.left) (φ' : t'.G.left ⟶ tX.G.left), IsGrpPullback t.G tX.G x φ →
    IsGrpPullback t'.G tX.G (spMap (algebraMap A A') ≫ x) φ' →
    ∀ (GG : PDivGroup p A) (GG' : PDivGroup p A') (θ : TorsionMap t.G GG) (θ' : TorsionMap t'.G GG')
      (c : Pdiv.omega t.G →ₗ[A] GG.omega) (c' : Pdiv.omega t'.G →ₗ[A'] GG'.omega) (f : GG' ≅ GG.baseChange A'),
      θ.IsOmega c → θ'.IsOmega c' →
      (∀ (n : ℕ) (B : Type) [CommRing B] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B]
        (z : Tors t.G (p ^ n) B) (z' : Tors t'.G (p ^ n) B), z.1.left ≫ φ = z'.1.left ≫ φ' →
          ∀ a, θ.pt n B z a = θ'.pt n B z' (f.hom.app n (1 ⊗ₜ a))) →
      ∀ (w : Pdiv.omega t.G) (w' : Pdiv.omega t'.G),
        (∀ (v : Pdiv.LieG t.G) (v' : Pdiv.LieG t'.G), v'.1.left ≫ φ' = spMap (dualMap (algebraMap A A')) ≫ v.1.left ≫ φ →
          w'.1 v' = algebraMap A A' (w.1 v)) →
        c' w' = omegaMap _ _ f.hom ((GG.toBase A').omega (c w))
def HTSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (X : Scheme.{0})
    [IsLocallyNoetherian X] (tX : SAB H X), X.IsSeparated → ∀ (A : Type) [CommRing A] [IsDomain A] (x : Sp A ⟶ X) (t : SAB H (Sp A))
    (φ : t.G.left ⟶ tX.G.left), IsGrpPullback t.G tX.G x φ → ∀ (GG : PDivGroup p A)
    (act : PDivGroup.Action (𝓞 E) GG) (pol : GG ≅ GG.dual) (θ : TorsionMap t.G GG) (ε : (PDivGroup.mu p A).Tate)
    (τ : Dw.La →+ GG.Tate) (hP : IsPropG Dw t GG act pol θ ε τ) (n : ℕ) (e : GG.height = n)
    (b : Module.Basis (Fin n) ℤ Dw.La) (c : Pdiv.omega t.G →ₗ[A] GG.omega), θ.IsOmega c →
    ∀ (η : Fin n → Pdiv.omega t.G), IsDlog (ct hP e b) e c η → ∀ (g : ℕ) (u : Fin g → Pdiv.LieG t.G),
    IsTanBasis tX x (fun i => (u i).1.left ≫ φ) → ∀ (C : SCF p) (κ : A →+* ↥(intO ↥C.S)),
    Set.range (spMap ((intO ↥C.S).subtype.comp κ) ≫ x) ⊆ abLocus tX.G →
    ∀ (a : Fin g → ↥C.S) (v : Sp (DualNumber ↥C.S) ⟶ tX.G.left),
      IsCombAtG tX (spMap ((intO ↥C.S).subtype.comp κ) ≫ x)
        (fun i => spMap (dualMap ((intO ↥C.S).subtype.comp κ)) ≫ (u i).1.left ≫ φ) a v →
      (v ∈ latHT tX p (spMap ((intO ↥C.S).subtype.comp κ) ≫ x) ↔
        (∀ j, ‖∑ i, (κ ((η j).1 (u i)) : ↥C.S) * a i‖ ≤ 1) ∧ ∀ i, ‖(p : ↥C.S) * a i‖ ≤ 1)
def RootSt : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : Vert.Model O) (p : ℕ) [Fact p.Prime] (o : ℕ)
    (ζ : Γ(B.X, ⊤)) (z : ∀ U : AffOp B.X, ℕ → U.Bp), IsPrimitiveRoot ζ (p ^ (o + 2)) →
    (∀ U n, IsPrimitiveRoot (z U n) (p ^ n)) →
    (∀ (U U' : AffOp B.X) (hle : U'.1 ≤ U.1) (n : ℕ), z U' n = AffOp.res hle (z U n)) →
    ∃ (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)), IsRootOfP p π (p - 1) ∧ (∀ k ≤ o, IsRootOfP p (γ k) (p ^ (k + 1))) ∧
      ∀ U, cstBp U π = z U 1 - 1 ∧ ∀ k ≤ o, cstBp U (γ k) = ∑ i ∈ Finset.range p, z U (k + 2) ^ i
def PairSt : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X] (F : X.Modules) (r : ℕ), GlobalTheory.VB.IsVB F r → ∀ U : AffOp X,
    Module.Finite U.Bp (U.Bp ⊗[Γ(X, U.1)] Γ(F, U.1)) ∧ Module.Projective U.Bp (U.Bp ⊗[Γ(X, U.1)] Γ(F, U.1)) ∧
    ∃ pr : U.Bp ⊗[Γ(X, U.1)] Γ(GlobalTheory.VB.dual F, U.1) →ₗ[U.Bp] Module.Dual U.Bp (U.Bp ⊗[Γ(X, U.1)] Γ(F, U.1)),
      Function.Bijective pr ∧ ∀ y w, pr (1 ⊗ₜ y) (1 ⊗ₜ w) = algebraMap Γ(X, U.1) U.Bp (GlobalTheory.VB.dualApp y le_rfl w)
def ActSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ)
    (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : LocM.Mdl Y i₀) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (B : Vert.Model O) (h : B.X ⟶ Z.X) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x →
    ∀ hfr : ∀ a, GlobalTheory.VB.IsFrame (GlobalTheory.TanSec.secX Z h x a),
      ∃ ρ : 𝓞 E →* End (GlobalTheory.VB.dual (GlobalTheory.TanSec.lieX Z h)),
        IsEqLat Z h x true (⟨GlobalTheory.VB.dual (GlobalTheory.TanSec.lieX Z h), ρ⟩ : AM B (𝓞 E)) fun a => (hfr a).coord
def FormSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ)
    (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : LocM.Mdl Y i₀) (X : Scheme.{0}) [IsIntegral X]
    (h : X ⟶ Z.X) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x →
    ∀ (hfr : ∀ a, GlobalTheory.VB.IsFrame (GlobalTheory.TanSec.secX Z h x a)) (U : AffOp X) (t : SAB H (Sp U.Bp))
      (φt : t.G.left ⟶ (Y Z.i).t.G.left), IsGrpPullback t.G (Y Z.i).t.G (U.toX ≫ h ≫ Z.π) φt →
      ∃ lam : U.Bp ⊗[Γ(X, U.1)] Γ(GlobalTheory.VB.dual (GlobalTheory.TanSec.lieX Z h), U.1) →ₗ[U.Bp] Pdiv.omega t.G,
        Function.Bijective lam ∧ FormLink Z h x (fun a => (hfr a).dual) U φt lam
def FormResSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ)
    (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : LocM.Mdl Y i₀) (X : Scheme.{0}) [IsIntegral X]
    (h : X ⟶ Z.X) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x → ToOpen Z h →
    ∀ (F : X.Modules) (s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)) (hs : ∀ a, GlobalTheory.VB.IsFrame (s a))
      (U U' : AffOp X) (hle : U'.1 ≤ U.1) (t : SAB H (Sp U.Bp)) (t' : SAB H (Sp U'.Bp))
      (φt : t.G.left ⟶ (Y Z.i).t.G.left) (φt' : t'.G.left ⟶ (Y Z.i).t.G.left),
      IsGrpPullback t.G (Y Z.i).t.G (U.toX ≫ h ≫ Z.π) φt → ∀ lam lam', FormLink Z h x hs U φt lam →
      FormLink Z h x hs U' φt' lam' → ∀ (σ : Γ(F, U.1)) (v : Pdiv.LieG t.G) (v' : Pdiv.LieG t'.G),
        v'.1.left ≫ φt' = spMap (dualMap (AffOp.res hle)) ≫ v.1.left ≫ φt →
          (lam' (1 ⊗ₜ resM F hle σ)).1 v' = AffOp.res hle ((lam (1 ⊗ₜ σ)).1 v)
def FormActSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ)
    (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : LocM.Mdl Y i₀) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (B : Vert.Model O) (h : B.X ⟶ Z.X) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x →
    ToOpen Z h → ∀ (F : AM B (𝓞 E)) (s : ∀ a : Fin Z.m, Fin r → Γ(F.V, h ⁻¹ᵁ (Z.U a).1)) (k : IsEqLat Z h x true F s)
      (U : AffOp B.X) (t : SAB H (Sp U.Bp)) (φt : t.G.left ⟶ (Y Z.i).t.G.left),
      IsGrpPullback t.G (Y Z.i).t.G (U.toX ≫ h ≫ Z.π) φt →
      (∀ a, (t.act.act a).left ≫ φt = φt ≫ ((Y Z.i).t.act.act a).left) → ∀ lam, FormLink Z h x k.2.2.1.frame U φt lam →
      ∀ (a : 𝓞 E) (σ : Γ(F.V, U.1)) (v v' : Pdiv.LieG t.G), v'.1 = v.1 ≫ t.act.act (H.bar a) →
        (lam (1 ⊗ₜ (F.ρ a : F.V ⟶ F.V).app _ σ)).1 v = (lam (1 ⊗ₜ σ)).1 v'
def TanSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ)
    (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : LocM.Mdl Y i₀) (X : Scheme.{0}) [IsIntegral X]
    (h : X ⟶ Z.X) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x →
    ∀ (F : X.Modules) (s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)) (hs : ∀ a, GlobalTheory.VB.IsFrame (s a))
      (U : AffOp X) (t : SAB H (Sp U.Bp)) (φt : t.G.left ⟶ (Y Z.i).t.G.left),
      IsGrpPullback t.G (Y Z.i).t.G (U.toX ≫ h ≫ Z.π) φt →
      ∀ lam : U.Bp ⊗[Γ(X, U.1)] Γ(F, U.1) →ₗ[U.Bp] Pdiv.omega t.G, Function.Bijective lam → FormLink Z h x hs U φt lam →
      ∀ (f : Fin r → Γ(F, U.1)), GlobalTheory.VB.IsFrame f → ∃ u : Fin r → Pdiv.LieG t.G,
        IsTanBasis (Y Z.i).t (U.toX ≫ h ≫ Z.π) (fun l => (u l).1.left ≫ φt) ∧
        (∀ l m, (lam (1 ⊗ₜ f m)).1 (u l) = if l = m then 1 else 0) ∧
        ∀ (k : Type) [Field k] (κ : U.Bp →+* k) (a : Fin Z.m) (φ : Γ(Z.X, (Z.U a).1) →+* k),
          spMap φ ≫ Z.chart a = spMap κ ≫ U.toX ≫ h → ∀ (cf : Fin r → k) (v : Sp (DualNumber k) ⟶ (Y Z.i).t.G.left),
            IsCombAtG (Y Z.i).t (spMap κ ≫ U.toX ≫ h ≫ Z.π) (fun i => (Z.fr a).bc φ (x i).1 (x i).2) cf v →
            IsCombAtG (Y Z.i).t (spMap κ ≫ U.toX ≫ h ≫ Z.π) (fun l => spMap (dualMap κ) ≫ (u l).1.left ≫ φt)
              (fun l => ∑ i, cf i * valF (spMap κ ≫ U.toX) _ (crd (hs a) (f l) i)) v
end GlobalTheory.ChainPts.SysB
end


