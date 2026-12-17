-- Prove2me | Definitions.hex_9b.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_SigmaSplit
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_SigmaSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:11:12.269484+00:00
-- url     : https://prove2.me/theorems/9b1a0f43-205d-51be-b1a7-484a733e6742
-- title:
--   Sigma Split
-- statement:
--   Definitions and structural lemmas for Sigma Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/SigmaSplit.lean

import Mathlib
import Definitions.hex_8b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelBaseChangeUniv
import Definitions.hex_ce.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePowerMapOfTotalSpacesIsPullback
import Definitions.hex_69.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HodgeTraceFromLefschetzAndGroupSide
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_d0.hex_69.Thm_GlobalTheory_UPel_HT_Gen_IsGGPullOver_comp
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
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
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_cb.hex_f6.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux1__94f92b22043b
import Theorems.hex_d9.hex_12.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux2__09dfafc3a222
import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_fe.hex_fd.Thm_P2M_UpperTheory_Reformulated_B_Qp7_summable_absNorm_rpow_inv__1131da3fa2ce
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_dc.hex_95.Thm_P2M_UpperTheory_Reformulated_B_RightCosetSpaceCompact_exists_isCompact_subset_mk_image__602cb71fd151
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open GlobalTheory.UPel.HT.Gen.BaseChange (down)
open GlobalTheory.GalV (Splits)
open UpperTheory.Gal.Int.Geo (KS Lv Mem IsTrans TIso)
namespace UpperTheory.Gal.LocalSmoothExtension
def MapEq : Prop :=
  ∀ (G : GDatum) (R : Type) [CommRing R] [Algebra ℚ R] (b : GBase G R) (N : ℕ) (S₁ S₂ S₃ : Scheme.{0}) (s₁ : S₁ ⟶ Sp R)
    (s₂ : S₂ ⟶ Sp R) (s₃ : S₃ ⟶ Sp R) (o₁ : GObj b N s₁) (o₂ : GObj b N s₂) (o₃ : GObj b N s₃) (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃)
    (m₂ : GObjMap o₂ o₃ g),
    (∀ m₁ : GObjMap o₁ o₂ f, ∃ n : GObjMap o₁ o₃ (f ≫ g), n.φ = m₁.φ ≫ m₂.φ) ∧
    ∀ m : GObjMap o₁ o₃ (f ≫ g), ∃ n : GObjMap o₁ o₂ f, n.φ ≫ m₂.φ = m.φ
def ModelBc : Prop :=
  ∀ (G : GDatum) (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂] [Algebra ℚ R₁] [Algebra ℚ R₂] (τ : R₁ →+* R₂) (gb₁ : GBase G R₁)
    (gb₂ : GBase G R₂) (hρ : gb₂.ρ = τ gb₁.ρ) (ht : ∀ i, gb₂.t i = τ.comp (gb₁.t i)) (N : ℕ) (M : GenModel gb₁ N),
    ∃ (M' : GenModel gb₂ N) (f : M'.X ⟶ M.X), IsPullback f M'.s M.s (spMap τ) ∧
      Nonempty (GObjMap (down hρ ht rfl M'.univ) M.univ f)
def HomEx : Prop :=
  ∀ (G : GDatum) (R : Type) [CommRing R] [Algebra ℚ R] (b : GBase G R) (N N' : ℕ) (S S₁ : Scheme.{0}) (s : S ⟶ Sp R)
    (s₁ : S₁ ⟶ Sp R) (f : S₁ ⟶ S) (o' : GObj b N' s) (o'' : GObj b N s) (o₁' : GObj b N' s₁) (o₁'' : GObj b N s₁)
    (m' : GObjMap o₁' o' f) (m'' : GObjMap o₁'' o'' f),
    (∀ ψ : o'.A ⟶ o''.A, IsMonHom ψ → ∃ ψ₁ : o₁'.A ⟶ o₁''.A, IsMonHom ψ₁ ∧ ψ₁.left ≫ m''.φ = m'.φ ≫ ψ.left) ∧
    (∀ ψ₁ ψ₂ : o₁'.A ⟶ o₁''.A, ψ₁.left ≫ m''.φ = ψ₂.left ≫ m''.φ → ψ₁ = ψ₂) ∧
    ∀ d : ℕ, ((𝟙 o₁'.A) ^ d).left ≫ m'.φ = m'.φ ≫ ((𝟙 o'.A) ^ d).left
def PolPull : Prop :=
  ∀ (G : GDatum) (R : Type) [CommRing R] [Algebra ℚ R] (b : GBase G R) (N N' : ℕ) (S S₁ : Scheme.{0}) (s : S ⟶ Sp R)
    (s₁ : S₁ ⟶ Sp R) (f : S₁ ⟶ S) (o' : GObj b N' s) (o'' : GObj b N s) (o₁' : GObj b N' s₁) (o₁'' : GObj b N s₁)
    (m' : GObjMap o₁' o' f) (m'' : GObjMap o₁'' o'' f) (ψ : o'.A ⟶ o''.A) (ψ₁ : o₁'.A ⟶ o₁''.A),
    ψ₁.left ≫ m''.φ = m'.φ ≫ ψ.left → ∀ c : ℕ, Nonempty (LBIso (Hecke.lbPow o'.P c) (o''.P.pull (Hecke.sq2 ψ))) →
      Nonempty (LBIso (Hecke.lbPow o₁'.P c) (o₁''.P.pull (Hecke.sq2 ψ₁)))
def TatePull : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [Algebra ℚ R] (b : GBase D.toG R) (N : ℕ) (S S₁ : Scheme.{0})
    (s : S ⟶ Sp R) (s₁ : S₁ ⟶ Sp R) (f : S₁ ⟶ S) (o : GObj b N s) (o₁ : GObj b N s₁) (m : GObjMap o₁ o f)
    (k : Type) [Field k] (t : Sp k ⟶ S₁) (I : TIso o (t ≫ f)),
    ∃ I₁ : TIso o₁ t, ∀ n y, (I₁.ev n y).left ≫ m.φ = (I.ev n y).left
def TransPull : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
    (b : GBase D.toG R) (N N' : ℕ) (S S₁ : Scheme.{0}) (s : S ⟶ Sp R) (s₁ : S₁ ⟶ Sp R) (f : S₁ ⟶ S), f ≫ s = s₁ →
    ∀ (o' : GObj b N' s) (o'' : GObj b N s) (o₁' : GObj b N' s₁) (o₁'' : GObj b N s₁)
    (m' : GObjMap o₁' o' f) (m'' : GObjMap o₁'' o'' f) (h : G.GAf) (ψ : o'.A ⟶ o''.A), IsTrans L h o' o'' ψ →
      ∃ ψ₁ : o₁'.A ⟶ o₁''.A, ψ₁.left ≫ m''.φ = m'.φ ≫ ψ.left ∧ IsTrans L h o₁' o₁'' ψ₁
def LegBc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    [Algebra ℚ R₁] [Algebra ℚ R₂] (τ : R₁ →+* R₂) (gb₁ : GBase D.toG R₁) (gb₂ : GBase D.toG R₂) (hρ : gb₂.ρ = τ gb₁.ρ)
    (ht : ∀ i, gb₂.t i = τ.comp (gb₁.t i)) (N N' : ℕ) (M : GenModel gb₁ N) (M' : GenModel gb₁ N') (P : GenModel gb₂ N)
    (P' : GenModel gb₂ N') (f : P.X ⟶ M.X) (f' : P'.X ⟶ M'.X), IsPullback f P.s M.s (spMap τ) →
    IsPullback f' P'.s M'.s (spMap τ) → ∀ (m : GObjMap (down hρ ht rfl P.univ) M.univ f)
    (m' : GObjMap (down hρ ht rfl P'.univ) M'.univ f') (h : G.GAf) (π : M'.X ⟶ M.X) (o : GObj gb₁ N M'.s)
    (ψ : M'.univ.A ⟶ o.A) (φ : GObjMap o M.univ π), π ≫ M.s = M'.s → IsTrans L h M'.univ o ψ →
    ∃ (π₁ : P'.X ⟶ P.X) (o₁ : GObj gb₂ N P'.s) (ψ₁ : P'.univ.A ⟶ o₁.A) (φ₁ : GObjMap o₁ P.univ π₁),
      π₁ ≫ P.s = P'.s ∧ IsTrans L h P'.univ o₁ ψ₁ ∧ π₁ ≫ f = f' ≫ π ∧
        (ψ₁.left ≫ φ₁.φ) ≫ m.φ = m'.φ ≫ ψ.left ≫ φ.φ
def PowComp : Prop :=
  ∀ (S₁ S₂ S₃ : Scheme.{0}) (A₁ : Over S₁) (A₂ : Over S₂) (A₃ : Over S₃) (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (e : S₁ ⟶ S₃)
    (φ : A₁.left ⟶ A₂.left) (χ : A₂.left ⟶ A₃.left) (ω : A₁.left ⟶ A₃.left) (h₁ : φ ≫ A₂.hom = A₁.hom ≫ f)
    (h₂ : χ ≫ A₃.hom = A₂.hom ≫ g) (h₃ : ω ≫ A₃.hom = A₁.hom ≫ e), f ≫ g = e → φ ≫ χ = ω → ∀ k : ℕ,
    GlobalTheory.KS.powMap f φ h₁ k ≫ GlobalTheory.KS.powMap g χ h₂ k = GlobalTheory.KS.powMap e ω h₃ k
def KNNormal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (M : ℕ),
    (∀ k ∈ L.KN 1, ∀ u ∈ L.KN M, k * u * k⁻¹ ∈ L.KN M) ∧ (0 < M → (L.KN M).relIndex (L.KN 1) ≠ 0)
def cntFn {Γ : Type} [Group Γ] (K K' M : Subgroup Γ) (h y : Γ) : ℂ :=
  (Nat.card {k : K' ⧸ M.subgroupOf K' // h * (k.out : Γ) * y ∈ K} : ℕ)
def CntFn : Prop :=
  ∀ (Γ : Type) [Group Γ] (K K' M : Subgroup Γ) (h : Γ), K ≤ K' → (∀ k ∈ K', ∀ u ∈ M, k * u * k⁻¹ ∈ M) →
    M.relIndex K' ≠ 0 → (∀ k ∈ K', ∀ u ∈ M, h * k * u * (h * k)⁻¹ ∈ K) →
    (∀ k ∈ K, ∀ y, cntFn K K' M h (k * y) = cntFn K K' M h y ∧ cntFn K K' M h (y * k) = cntFn K K' M h y) ∧
    (∀ y, cntFn K K' M h y ≠ 0 → ∃ k ∈ K, ∃ c ∈ K', y⁻¹ = k * (h * c)) ∧
    {y : Γ ⧸ K | cntFn K K' M h y.out ≠ 0}.Finite
def CntSum : Prop :=
  ∀ (Γ : Type) [Group Γ] (K K' M : Subgroup Γ) (h : Γ), M ≤ K → K ≤ K' → (∀ k ∈ K', ∀ u ∈ M, k * u * k⁻¹ ∈ M) →
    (∀ k ∈ K', ∀ u ∈ M, h * k * u * (h * k)⁻¹ ∈ K) →
    ∀ [Fintype (K' ⧸ K.subgroupOf K')] (Δ : Type) [Fintype Δ] (r : Δ → Γ), (∀ x, r x ∈ K) →
    (∀ k ∈ K, ∃! x, k * (r x)⁻¹ ∈ M) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (P : Γ → V),
    (∀ k ∈ K, ∀ c ∈ K', P (k * (h * c)) = P (h * c)) →
      ∑ z : (K' ⧸ K.subgroupOf K') × Δ, P (h * (z.1.out : Γ) * r z.2) = ∑ᶠ y : Γ ⧸ K, cntFn K K' M h y.out • P y.out⁻¹
def SigmaFEt : Prop :=
  ∀ (Y Z : Scheme.{0}) (s : Y ⟶ Z) [IsFinite s] [Etale s] (I : Type) [Finite I],
    IsFinite (Sigma.desc fun _ : I => s) ∧ Etale (Sigma.desc fun _ : I => s)
def SigmaSplit : Prop :=
  ∀ (Y Z W : Scheme.{0}) (s : Y ⟶ Z) [IsFinite s] [Etale s] (I : Type) [Finite I] (c : W ⟶ Z) (Δ : Type) [Finite Δ]
    (σ : Δ → (W ⟶ Y)), Splits s c σ →
    Splits (Sigma.desc fun _ : I => s) c fun z : I × Δ => σ z.2 ≫ Sigma.ι (fun _ : I => Y) z.1
end UpperTheory.Gal.LocalSmoothExtension


