-- Prove2me | Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:30:25.474005+00:00
-- url     : https://prove2.me/theorems/487543fa-0b00-5df1-a9b5-ad7aa5caed28
-- title:
--   Level Change
-- statement:
--   Definitions and structural lemmas for Level Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/LevelChange.lean

import Definitions.hex_b7.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_IsCoordA
import Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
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
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
namespace UpperTheory.Gal.W2
def RhoSig : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), D.a = 1 → D.m = 1 → ∀ t₀ : D.F →+* ℂ, (∀ i, D.tau i = t₀) →
    ∃ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀
def GUnif : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), D.a = 1 → D.m = 1 → ∀ t₀ : D.F →+* ℂ, (∀ i, D.tau i = t₀) →
    ∀ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀ → ∀ (gb : GBase D.toG ℂ), IsStd D gb → ∀ N : ℕ, 3 ≤ N → N.Coprime p → ∀ X : GenModel gb N,
    SmoothOfRelativeDimension (D.n - 1) X.s ∧ QuasiCompact X.s ∧ IsSeparated X.s ∧
    ∃ (hX : SmoothOfRelativeDimension D.g X.univ.A.hom) (hL : _), FineAt (gfam X.univ hX hL) (RingHom.id ℂ) ρ N (D.Cls N) ∧
      Nonempty (Unif (gfam X.univ hX hL) (RingHom.id ℂ) ρ N (D.Cls N))
def SheetOf : Prop :=
  ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (Λ : Type) (F : Fam ℂ O Λ g) (N : ℕ)
    (Cl : ∀ D' : PLat O bar, (Λ → D'.La) → Prop) (U : Unif F (RingHom.id ℂ) ρ N Cl) (i : Fin U.n), 3 ≤ N → FullMark N (U.Di i) (U.t i) →
    ∃ S : Sheet F.s F.A (U.Di i) ρ, (∀ P, S.u P = U.u i P) ∧ ∀ P z, (S.ex P z).left = (U.ex i P z).left
def FixFinite : Prop :=
  ∀ (Z Y : Scheme.{0}) (sZ : Z ⟶ Sp ℂ) (s' : Y ⟶ Sp ℂ) (d : ℕ) (c₁ c₂ : Y ⟶ Z) (h₁ : c₁ ≫ sZ = s') (h₂ : c₂ ≫ sZ = s'),
    IsSeparated sZ → QuasiCompact s' → LocallyOfFiniteType s' →
    (∀ y : CxPts s' (RingHom.id ℂ), y.1 ≫ c₁ = y.1 ≫ c₂ → ∃ A, GlobalTheory.W1.IsTan d c₁ c₂ h₁ h₂ y A ∧ (1 - A).det ≠ 0) →
    {y : CxPts s' (RingHom.id ℂ) | y.1 ≫ c₁ = y.1 ≫ c₂}.Finite
def PDicEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.a = 1 → D.m = 1 → ∀ B : GlobalTheory.LKCx.Form G, Nonempty (PDic L B.β)
def RDicEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.a = 1 → D.m = 1 → ∀ (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → ∀ (t₀ : D.F →+* ℂ), (∀ i, D.tau i = t₀) → ∀ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀ → ∀ B : GlobalTheory.LKCx.Form G, Nonempty (RDic L v B.β ρ t₀)
def RdAct : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (B : GlobalTheory.LKCx.Form G) (y : GlobalTheory.LKCx.grp G B.β) (h₁ h₂ : G.GAf) (w : VQ D),
    rd L (trivX B) h₁ (actY L y w) = L.actG (h₁⁻¹ * B.toAf y * h₂) (rd L (trivX B) h₂ w)
def RdForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (B : GlobalTheory.LKCx.Form G) (h₁ : G.GAf), ∃ c : (AfP p)ˣ, ∀ u w : VQ D,
    (D.EF.baseChange ℚ).baseChange (AfP p) (rd L (trivX B) h₁ u) (rd L (trivX B) h₁ w) =
      (c : AfP p) * algebraMap ℚ (AfP p) (formB L B.β u w)
def RdDense : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (h₁ : G.GAf) (n : ℕ), 0 < n → ∀ z : AfP p ⊗[ℚ] VQ D,
    ∃ w : VQ D, ∃ e ∈ LaHat D, z = rd L x h₁ w + n • e
def AdOfWit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (B : GlobalTheory.LKCx.Form G) (D' : PLat D.O D.inv) (j : D'.La →+ VQ D), IsPlace L B.β D' j →
    ∀ f nu, IsWit D' f nu → ∃ h₁, Reads L (trivX B) D' f j h₁
def WitOfAd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (B : GlobalTheory.LKCx.Form G) (N : ℕ), 0 < N → N.Coprime p → ∀ (h₁ : G.GAf) (M : AddSubgroup (VQ D)), IsPLat D M →
    (∃ s : ℚ, 0 < s ∧ PerfAt L B.β s M) → ∃ (D' : PLat D.O D.inv) (t : D.La → D'.La) (j : D'.La →+ VQ D), D.Cls N D' t ∧ IsPlace L B.β D' j ∧
      IsCoordA L (trivX B) N D' t j h₁ ∧ IsLocP D' j M
def CoordKN : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (N : ℕ), 0 < N → N.Coprime p → ∀ (D' : PLat D.O D.inv) (t : D.La → D'.La) (j : D'.La →+ VQ D) (h₁ h₂ : G.GAf),
    IsCoordA L x N D' t j h₁ → (IsCoordA L x N D' t j h₂ ↔ h₂⁻¹ * h₁ ∈ L.KN N)
def PlaceEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.a = 1 → D.m = 1 → ∀ (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → ∀ (t₀ : D.F →+* ℂ), (∀ i, D.tau i = t₀) → ∀ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀ → ∀ (N : ℕ) (D' : PLat D.O D.inv) (t : D.La → D'.La), D.Cls N D' t → (∃ P, IsPeriod D' ρ P) →
    ∃ (q : GlobalTheory.LKCx.FCls G) (j : D'.La →+ VQ D), IsPlace L (Quot.out q).β D' j
def PlacePer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (β : G.Cˣ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (D' : PLat D.O D.inv) (j : D'.La →+ VQ D), IsPlace L β D' j →
    (∀ P, IsPeriod D' ρ P → ∃ Q, IsPerQ L β ρ Q ∧ ∀ u, Q (j u) = P u) ∧
    ∀ Q, IsPerQ L β ρ Q → 2 * D.g = Module.finrank ℤ D.La → IsPeriod D' ρ (Q.comp j)
def PlaceLoc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (β : G.Cˣ) (D' : PLat D.O D.inv) (j : D'.La →+ VQ D), IsPlace L β D' j → HalfPerf p D' →
    ∃ M, IsPLat D M ∧ (∃ s : ℚ, 0 < s ∧ PerfAt L β s M) ∧ IsLocP D' j M
def LatForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (β β' : G.Cˣ) (D' D'' : PLat D.O D.inv) (j : D'.La →+ VQ D) (j'' : D''.La →+ VQ D), IsPlace L β D' j →
    IsPlace L β' D'' j'' → ∀ (w : D''.La →ₗ[D.O] D'.La) (m : ℤ), 0 < m → (∀ u u', D'.EF (w u) (w u') = m * D''.EF u u') →
    ∃ (y : G.Cˣ) (s : ℚˣ), 0 < (s : ℚ) ∧ (y : G.C) * β' * sh G y = algebraMap ℚ G.C s * β ∧ ∀ u, j (w u) = L.rep (y : G.C) (j'' u)
def ClsScalar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (N N' : ℕ) (D' : PLat D.O D.inv) (t : D.La → D'.La) (D'' : PLat D.O D.inv) (t'' : D.La → D''.La), D.Cls N D' t → D.Cls N' D'' t'' →
    ∀ (w : D''.La ≃+ D'.La) (r : ℚ), 0 < r → (∀ u u', (D'.EF (w u) (w u') : ℚ) = r * D''.EF u u') → r = 1
def LatIso : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (B : GlobalTheory.LKCx.Form G) (PD : PDic L B.β) (N : ℕ), 0 < N → N.Coprime p →
    ∀ (D' : PLat D.O D.inv) (t : D.La → D'.La) (D'' : PLat D.O D.inv) (t'' : D.La → D''.La) (j : D'.La →+ VQ D) (j'' : D''.La →+ VQ D) (a a'' : G.GAf × Gr G 1) (N₁ N₂ : ℕ) t₁ t₂,
    D.Cls N₁ D' t₁ → D.Cls N₂ D'' t₂ → IsPlace L B.β D' j → IsPlace L B.β D'' j'' → IsCoordA L (trivX B) N D' t j a.1 →
    IsCoordA L (trivX B) N D'' t'' j'' a''.1 → IsLocP D' j (PD.lat a.2) → IsLocP D'' j'' (PD.lat a''.2) →
    ∀ y : GlobalTheory.LKCx.grp G B.β, (a.1⁻¹ * B.toAf y * a''.1 ∈ L.KN N ∧ a.2⁻¹ * GlobalTheory.LKCx.toP1 G B.β y * a''.2 ∈ (KHT p G.m G.n 1 G.Fw)) ↔
      ∃ w : D''.La ≃ₗ[D.O] D'.La, IsMarkedIsom N D'' D' t'' t w ∧ ∀ u, j (w u) = actY L y (j'' u)
def CoordEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.a = 1 → D.m = 1 → ∀ (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → ∀ (t₀ : D.F →+* ℂ), (∀ i, D.tau i = t₀) → ∀ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀ → ∀ (PD : ∀ B : GlobalTheory.LKCx.Form G, PDic L B.β) (RD : ∀ B : GlobalTheory.LKCx.Form G, RDic L v B.β ρ t₀) (N : ℕ), 0 < N → N.Coprime p → ∀ (D' : PLat D.O D.inv) (t : D.La → D'.La) (P : D'.La →+ (Fin D.g → ℂ)), D.Cls N D' t → IsPeriod D' ρ P →
    ∃ (q : GlobalTheory.LKCx.FCls G) (a : GlobalTheory.LKCx.Dat G v (Quot.out q).β) (j : D'.La →+ VQ D),
      IsCoord L (Quot.out q) (PD _) (RD _) N D' t P j a
def CoordOcc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.a = 1 → D.m = 1 → ∀ (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → ∀ (t₀ : D.F →+* ℂ), (∀ i, D.tau i = t₀) → ∀ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀ → ∀ (PD : ∀ B : GlobalTheory.LKCx.Form G, PDic L B.β) (RD : ∀ B : GlobalTheory.LKCx.Form G, RDic L v B.β ρ t₀) (N : ℕ), 0 < N → N.Coprime p → ∀ (B : GlobalTheory.LKCx.Form G) (a : GlobalTheory.LKCx.Dat G v B.β),
    ∃ (D' : PLat D.O D.inv) (t : D.La → D'.La) (P : D'.La →+ (Fin D.g → ℂ)) (j : D'.La →+ VQ D), D.Cls N D' t ∧ IsPeriod D' ρ P ∧ IsCoord L B (PD _) (RD _) N D' t P j a
def CoordIso : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (v : InfinitePlace G.F) (t₀ : D.F →+* ℂ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (PD : ∀ B : GlobalTheory.LKCx.Form G, PDic L B.β) (RD : ∀ B : GlobalTheory.LKCx.Form G, RDic L v B.β ρ t₀) (N : ℕ), 0 < N → N.Coprime p →
    ∀ (D' : PLat D.O D.inv) (t : D.La → D'.La) (P : D'.La →+ (Fin D.g → ℂ)) (D'' : PLat D.O D.inv) (t'' : D.La → D''.La) (P'' : D''.La →+ (Fin D.g → ℂ)),
    D.Cls N D' t → D.Cls N D'' t'' → ∀ (q q'' : GlobalTheory.LKCx.FCls G) (a : GlobalTheory.LKCx.Dat G v (Quot.out q).β)
      (a'' : GlobalTheory.LKCx.Dat G v (Quot.out q'').β) j j'', IsCoord L (Quot.out q) (PD _) (RD _) N D' t P j a →
      IsCoord L (Quot.out q'') (PD _) (RD _) N D'' t'' P'' j'' a'' →
      ((∃ (w : D''.La ≃ₗ[D.O] D'.La) (h : (Fin D.g → ℂ) ≃ₗ[ℂ] (Fin D.g → ℂ)), IsMarkedIsom N D'' D' t'' t w ∧ ∀ u, P (w u) = h (P'' u)) ↔
        (⟨q, Quot.mk _ a⟩ : GlobalTheory.LKCx.AllPts G v (L.KN N) (KHT p G.m G.n 1 G.Fw)) = ⟨q'', Quot.mk _ a''⟩)
def CoordMove : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (v : InfinitePlace G.F) (t₀ : D.F →+* ℂ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (B : GlobalTheory.LKCx.Form G) (PD : PDic L B.β) (RD : RDic L v B.β ρ t₀) (N : ℕ)
    (D' : PLat D.O D.inv) (t : D.La → D'.La) (P : D'.La →+ (Fin D.g → ℂ)) (D'' : PLat D.O D.inv) (t'' : D.La → D''.La) (P'' : D''.La →+ (Fin D.g → ℂ))
    (w : D''.La ≃ₗ[D.O] D'.La), IsMarkedIsom N D'' D' t'' t w → (∀ u, P'' u = P (w u)) → ∀ (j : D'.La →+ VQ D) (j'' : D''.La →+ VQ D),
    (∀ u, j'' u = j (w u)) → ∀ a, IsCoord L B PD RD N D' t P j a → IsCoord L B PD RD N D'' t'' P'' j'' a
def UnifG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.a = 1 → D.m = 1 → ∀ (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → ∀ (t₀ : D.F →+* ℂ), (∀ i, D.tau i = t₀) → ∀ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀ → ∀ (PD : ∀ B : GlobalTheory.LKCx.Form G, PDic L B.β) (RD : ∀ B : GlobalTheory.LKCx.Form G, RDic L v B.β ρ t₀) (N : ℕ), 0 < N → N.Coprime p → ∀ (F : Fam ℂ D.O D.La D.g) (U : Unif F (RingHom.id ℂ) ρ N (D.Cls N)),
    ∃ Φ : CxPts F.s (RingHom.id ℂ) ≃ GlobalTheory.LKCx.AllPts G v (L.KN N) (KHT p G.m G.n 1 G.Fw), ∀ x, ∃ (q : GlobalTheory.LKCx.FCls G) (a : GlobalTheory.LKCx.Dat G v (Quot.out q).β)
      (i : Fin U.n) (P : (U.Di i).La →+ (Fin D.g → ℂ)) (j : (U.Di i).La →+ VQ D), Φ x = ⟨q, Quot.mk _ a⟩ ∧ IsPeriod (U.Di i) ρ P ∧
      x.1 = U.u i P ∧ IsCoord L (Quot.out q) (PD _) (RD _) N (U.Di i) (U.t i) P j a
def StabTriv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.a = 1 → D.m = 1 → ∀ (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → ∀ (t₀ : D.F →+* ℂ), (∀ i, D.tau i = t₀) → ∀ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀ → ∀ (PD : ∀ B : GlobalTheory.LKCx.Form G, PDic L B.β) (RD : ∀ B : GlobalTheory.LKCx.Form G, RDic L v B.β ρ t₀) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (B : GlobalTheory.LKCx.Form G) (a : GlobalTheory.LKCx.Dat G v B.β) (y : GlobalTheory.LKCx.grp G B.β),
    Sees B (L.KN N : Set G.GAf) a y → y = 1
def IsogCoord : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (B : GlobalTheory.LKCx.Form G) (N N' : ℕ), 0 < N → N.Coprime p → 0 < N' → N'.Coprime p → ∀ h : G.GAf, (∀ u ∈ L.KN N', h * u * h⁻¹ ∈ L.KN N) →
    ∀ (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (D' : PLat D.O D.inv) (t : D.La → D'.La) (D'' : PLat D.O D.inv) (t'' : D.La → D''.La) P P'' (inc : D'.La →ₗ[D.O] D''.La) (d : ℕ),
    IsPeriod D' ρ P → IsPeriod D'' ρ P'' → (∀ u, P'' (inc u) = P u) → d.Coprime p → (∀ u'', ∃ u, inc u = d • u'') →
    ∀ f nu f'' nu'', IsWit D' f nu → IsWit D'' f'' nu'' → (∀ a, ∃ u, f N' a = t a + N' • u) → (∀ a, ∃ u, f'' N a = t'' a + N • u) →
    (∀ n : ℕ, 0 < n → n.Coprime p → ∀ a b : D.La,
      (∃ u, inc (f n a) = f'' n b + n • u) ↔ ∃ w ∈ LaHat D, L.actG h (inAf D a) = inAf D b + n • w) →
    ∀ (j : D'.La →+ VQ D) (h₁ : G.GAf) (M : AddSubgroup (VQ D)), IsPlace L B.β D' j → IsCoordA L (trivX B) N' D' t j h₁ → IsLocP D' j M →
    ∃ j'' : D''.La →+ VQ D, (∀ u, j'' (inc u) = j u) ∧ IsPlace L B.β D'' j'' ∧ IsCoordA L (trivX B) N D'' t'' j'' (h₁ * h⁻¹) ∧
      IsLocP D'' j'' M
def RegSep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → ∀ (B : GlobalTheory.LKCx.Form G) (a : GlobalTheory.LKCx.Dat G v B.β) (y : GlobalTheory.LKCx.grp G B.β),
    GlobalTheory.LKCx.FixL G v B.β y a.2.1 → GlobalTheory.LKCx.RegAf G (a.1.1⁻¹ * B.toAf y * a.1.1) →
    (minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).natDegree = G.n ∧ (minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).Separable
def InvMin : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] [Nontrivial A] (u : Aˣ),
    minpoly K ((u⁻¹ : Aˣ) : A) = invPoly (minpoly K (u : A)) ∧ (minpoly K ((u⁻¹ : Aˣ) : A)).natDegree = (minpoly K (u : A)).natDegree ∧
    ((minpoly K (u : A)).Separable → (minpoly K ((u⁻¹ : Aˣ) : A)).Separable)
def MinBridge : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (β : G.Cˣ) (D' : PLat D.O D.inv) (j : D'.La →+ VQ D), IsPlace L β D' j → ∀ (ga : D'.La →ₗ[D.O] D'.La) (c : G.C),
    (∀ u, j (ga u) = L.rep c (j u)) → IsMinOf (algebraMap (𝓞 D.F) D.O) ga ((minpoly G.F c).map (L.e.symm : G.F →+* D.F))
def EigSame : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (c : G.F[X] → ℂ → ℂ) (B : GlobalTheory.LKCx.Form G) (K : Subgroup G.GAf) (S : Set G.GAf),
    (∀ u ∈ K, ∀ g, u⁻¹ * g * u ∈ S ↔ g ∈ S) → ∀ a a' : GlobalTheory.LKCx.Dat G v B.β,
    (Quot.mk _ a : GlobalTheory.LKCx.Form.Pts v B K (KHT p G.m G.n 1 G.Fw)) = Quot.mk _ a' → ∃ E : GlobalTheory.LKCx.grp G B.β ≃ GlobalTheory.LKCx.grp G B.β, E 1 = 1 ∧ ∀ y,
      (Sees B S a y ↔ Sees B S a' (E y)) ∧ (Sees B S a y →
        minpoly G.F ((((E y : GlobalTheory.LKCx.grp G B.β) : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) = minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) ∧
        GlobalTheory.RootSumWeights.eigL G v B.β (E y) a'.2.1 = GlobalTheory.RootSumWeights.eigL G v B.β y a.2.1)
def SumPts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (c : G.F[X] → ℂ → ℂ) (K : Subgroup G.GAf) (S : Set G.GAf),
    (∀ u ∈ K, ∀ g, u⁻¹ * g * u ∈ S ↔ g ∈ S) →
    (∀ (B : GlobalTheory.LKCx.Form G) (a : GlobalTheory.LKCx.Dat G v B.β) y, Sees B (K : Set G.GAf) a y → y = 1) →
    (∀ (B : GlobalTheory.LKCx.Form G) (a : GlobalTheory.LKCx.Dat G v B.β) y y', Sees B S a y → Sees B S a y' → y = y') →
    ∀ (T : Type) (Φ : T ≃ GlobalTheory.LKCx.AllPts G v K (KHT p G.m G.n 1 G.Fw)) (Fb : Finset T) (w : T → ℂ),
    (∀ x, ∃ (q : GlobalTheory.LKCx.FCls G) (a : GlobalTheory.LKCx.Dat G v (Quot.out q).β), Φ x = ⟨q, Quot.mk _ a⟩ ∧ (x ∈ Fb ↔ ∃ y, Sees (Quot.out q) S a y) ∧
      ∀ y, Sees (Quot.out q) S a y → w x = c (minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) (GlobalTheory.RootSumWeights.eigL G v _ y a.2.1)) →
    ∑ x ∈ Fb, w x = GlobalTheory.RootSumWeights.cxTotalM G v c K (S.indicator 1) (KHT p G.m G.n 1 G.Fw) (((KHT p G.m G.n 1 G.Fw) : Set (Gr G 1)).indicator 1)
def LevelChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (c : G.F[X] → ℂ → ℂ) (K K' : Subgroup G.GAf) (h : G.GAf),
    K' ≤ GlobalTheory.HeckeCorr.heckeLevel K h⁻¹ → K'.relIndex K ≠ 0 →
    (∀ (B : GlobalTheory.LKCx.Form G) (a : GlobalTheory.LKCx.Dat G v B.β) y, Sees B (K : Set G.GAf) a y → y = 1) →
    {x : GlobalTheory.LKCx.AllPts G v K' (KHT p G.m G.n 1 G.Fw) | ∃ y, Sees (Quot.out x.1) {g | h * g ∈ K} (Quot.out x.2) y}.Finite →
    GlobalTheory.RootSumWeights.cxTotalM G v c K' ({g | h * g ∈ K}.indicator 1) (KHT p G.m G.n 1 G.Fw) (((KHT p G.m G.n 1 G.Fw) : Set (Gr G 1)).indicator 1) =
      (K'.relIndex (GlobalTheory.HeckeCorr.heckeLevel K h⁻¹) : ℂ) *
        GlobalTheory.RootSumWeights.cxTotalM G v c K (Formalism.UG.dosetInd ℂ K h⁻¹) (KHT p G.m G.n 1 G.Fw) (((KHT p G.m G.n 1 G.Fw) : Set (Gr G 1)).indicator 1)
def AdCore : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (β : G.Cˣ) (D' : PLat D.O D.inv) (j : D'.La →+ VQ D), IsPlace L β D' j → ∀ f nu, IsWit D' f nu →
    ∃ (x : (AfP p ⊗[ℚ] G.C)ˣ) (c : (AfP p)ˣ), Triv G (AfP p) β x c ∧ Reads L x D' f j 1
def Rigid : Prop :=
  ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (Λ : Type) (N : ℕ) (D' : PLat O bar) (t : Λ → D'.La)
    (P : D'.La →+ (Fin g → ℂ)) (w : D'.La ≃ₗ[O] D'.La) (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)), 3 ≤ N → FullMark N D' t → IsPeriod D' ρ P →
    IsMarkedIsom N D' D' t t w → (∀ u, P (w u) = h (P u)) → ∀ u, w u = u
def IsogForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (h : G.GAf) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (D' D'' : PLat D.O D.inv) P P'' (inc : D'.La →ₗ[D.O] D''.La),
    IsPeriod D' ρ P → IsPeriod D'' ρ P'' → (∀ u, P'' (inc u) = P u) → ∀ f nu f'' nu'', IsWit D' f nu → IsWit D'' f'' nu'' →
    (∀ n : ℕ, 0 < n → n.Coprime p → ∀ a b : D.La,
      (∃ u, inc (f n a) = f'' n b + n • u) ↔ ∃ w ∈ LaHat D, L.actG h (inAf D a) = inAf D b + n • w) →
    ∃ r : ℚ, 0 < r ∧ ∀ u u', (D''.EF (inc u) (inc u') : ℚ) = r * D'.EF u u'
def FixLine : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (v : InfinitePlace G.F) (t₀ : D.F →+* ℂ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (β : G.Cˣ) (RD : RDic L v β ρ t₀) (Q : VQ D →+ (Fin D.g → ℂ))
    (z : GlobalTheory.LKCx.PosV G v β), IsPerQ L β ρ Q → RD.rel Q z.1 → ∀ y : GlobalTheory.LKCx.grp G β,
    (GlobalTheory.LKCx.FixL G v β y z.1 ↔ ∃ H : Matrix (Fin D.g) (Fin D.g) ℂ, ∀ w, Q (actY L y w) = H *ᵥ Q w) ∧ (GlobalTheory.LKCx.FixL G v β y z.1 → GlobalTheory.LKCx.FixL G v β y⁻¹ z.1)
def ActY : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (β : G.Cˣ) (y : GlobalTheory.LKCx.grp G β),
    (∀ u w, formB L β (actY L y u) (actY L y w) = (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ) * formB L β u w) ∧
    (∀ c w, actY L y (actQ D c w) = actQ D c (actY L y w)) ∧
    (∀ (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (Q Q' : VQ D →+ (Fin D.g → ℂ)), IsPerQ L β ρ Q → (∀ w, Q' (actY L y w) = Q w) → IsPerQ L β ρ Q') ∧
    ∀ (v : InfinitePlace G.F) (z : GlobalTheory.LKCx.PosV G v β), sh G β = β → ∃ z' : GlobalTheory.LKCx.PosV G v β,
      z'.1 = (GlobalTheory.LKCx.toV G v β y : Matrix (Fin G.n) (Fin G.n) ℂ) *ᵥ z.1
def IntMult : Prop :=
  ∀ (O : Type) [Ring O] (bar : O → O) (D' : PLat O bar) (ga : D'.La →ₗ[O] D'.La) (r : ℚ), 0 < r →
    (∀ u u', (D'.EF (ga u) (ga u') : ℚ) = r * D'.EF u u') → ∃ m : ℤ, 0 < m ∧ ∀ u u', D'.EF (ga u) (ga u') = m * D'.EF u u'
def ModelEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → Nonempty (Model b N)
def GenCmp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (R' : Type) [CommRing R'] [Algebra ℚ R'] (φ : R →+* R') (gb : GBase D.toG R'), gb.ρ = φ b.ρ → (∀ i, gb.t i = φ.comp (b.t i)) → ∀ (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (M : Model b N) (X : GenModel gb N), ∃ j : X.X ⟶ pullback M.s (spMap φ), IsOpenImmersion j ∧ IsClosedImmersion j ∧ j ≫ pullback.snd _ _ = X.s ∧ IsGPull X.univ M.univ (j ≫ pullback.fst _ _)
def GenPts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (φ : R →+* ℂ) (gb : GBase D.toG ℂ), gb.ρ = φ b.ρ → (∀ i, gb.t i = φ.comp (b.t i)) → ∀ (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (M : Model b N) (X : GenModel gb N) (j : X.X ⟶ pullback M.s (spMap φ)), IsOpenImmersion j → IsClosedImmersion j → j ≫ pullback.snd _ _ = X.s → IsGPull X.univ M.univ (j ≫ pullback.fst _ _) → ∀ y' : Sp ℂ ⟶ M.X, y' ≫ M.s = spMap φ → ∃! y : Sp ℂ ⟶ X.X, y ≫ X.s = 𝟙 _ ∧ y ≫ j ≫ pullback.fst _ _ = y'
def BaseC : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), D.a = 1 → D.m = 1 → ∀ t₀ : D.F →+* ℂ, (∀ i, D.tau i = t₀) →
    ∀ ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ, IsSigD D ρ t₀ → ∀ gb : GBase D.toG ℂ, IsStd D gb →
    ∃ b : Base D ℂ, gb.ρ = b.ρ ∧ (∀ i, gb.t i = (RingHom.id ℂ).comp (b.t i)) ∧ b.IsType (RingHom.id ℂ) ρ
def GFine : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (b : Base D ℂ) (gb : GBase D.toG ℂ) (N : ℕ) (M : Model b N) (X : GenModel gb N)
    (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (h : SmoothOfRelativeDimension D.g M.univ.A.hom) (hL) (f : X.X ⟶ M.X), f ≫ M.s = X.s → IsGPull X.univ M.univ f →
    (∀ y' : Sp ℂ ⟶ M.X, y' ≫ M.s = spMap (RingHom.id ℂ) → ∃! y : Sp ℂ ⟶ X.X, y ≫ X.s = 𝟙 _ ∧ y ≫ f = y') →
    FineAt (M.univ.fam h hL) (RingHom.id ℂ) ρ N (D.Cls N) →
    ∃ (hX : SmoothOfRelativeDimension D.g X.univ.A.hom) (hL' : _), FineAt (gfam X.univ hX hL') (RingHom.id ℂ) ρ N (D.Cls N)
end UpperTheory.Gal.W2


