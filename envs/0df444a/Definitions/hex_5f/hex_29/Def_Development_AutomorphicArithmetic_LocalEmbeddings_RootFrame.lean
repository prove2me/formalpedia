-- Prove2me | Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:37:08.546957+00:00
-- url     : https://prove2.me/theorems/5f29667f-a69d-5e51-807a-161e2d29fd3b
-- title:
--   Root Frame
-- statement:
--   Definitions and structural lemmas for Root Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/RootFrame.lean

import Mathlib
import Definitions.hex_c8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFrames
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_87.hex_ac.Thm_GlobalTheory_PreTorusInvariance_vals
import Theorems.hex_2e.hex_73.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_vals
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_PreUnif_IsPullMap_vals
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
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
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RootFrame
def colMinor {K : Type} [CommRing K] {n r : ℕ} (X : Matrix (Fin n) (Fin r) K) (k : ℕ) (hk : k ≤ r) (σ : Fin k → Fin n) : K :=
  (Matrix.of fun a l : Fin k => X (σ a) (Fin.castLE hk l)).det
def lead {K : Type} [CommRing K] {n r : ℕ} (X : Matrix (Fin n) (Fin r) K) (σ : Fin r → Fin n) (k : ℕ) (hk : k ≤ r) : K :=
  colMinor X k hk fun a => σ (Fin.castLE hk a)
def cram {K : Type} [Field K] {n r : ℕ} (X : Matrix (Fin n) (Fin r) K) (σ : Fin r → Fin n) : Matrix (Fin n) (Fin r) K :=
  Matrix.of fun ρ k => colMinor X (k + 1) k.2 (fun a => if (a : ℕ) < k then σ (Fin.castLE k.2 a) else ρ) /
    lead X σ (k + 1) k.2
def lo {r s N : ℕ} (h : r + s = N) (i : Fin r) : Fin N := ⟨i, by omega⟩
def hi {r s N : ℕ} (h : r + s = N) (l : Fin s) : Fin N := ⟨N - 1 - l, by omega⟩
def joinM {K : Type} {r s N : ℕ} (h : r + s = N) (M : Matrix (Fin N) (Fin r) K) (L : Matrix (Fin N) (Fin s) K) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun k i => if hi : (i : ℕ) < r then M k ⟨i, hi⟩ else L k ⟨N - 1 - i, by omega⟩
def covMat {K : Type} [CommRing K] {M N g r : ℕ} (T : Fin N → Fin M → K) (h : Fin M → Fin g → K) (A : Fin r → Fin g → K) :
    Matrix (Fin N) (Fin r) K :=
  Matrix.of fun j i => ∑ m, T j m * ∑ k, h m k * A i k
section Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def Tst (V : Cover Y) (W : Y.X.Opens) (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) (e : TrueGeo.Ext v) (y : AlgPt Y)
    (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X) : Prop :=
  resP v = p ∧ below y.1 ∈ W ∧ z ≫ V.π = y.1 ∧ spMap e.O.subtype ≫ yt = z ≫ V.j
def locM (V : Cover Y) {n r : ℕ} (X : Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn)
    (x : Y.X) : Matrix (Fin n) (Fin r) V.G.functionField :=
  X * ((T x).map V.φ)⁻¹
def vals (V : Cover Y) {n r : ℕ} (X : Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn)
    (z : Sp (AlgebraicClosure F) ⟶ V.G) (x : Y.X) : Matrix (Fin n) (Fin r) (AlgebraicClosure F) :=
  (locM V X T x).map (TrueGeo.valAt z)
def PowRead (V : Cover Y) (p : ℕ) (f : Y.X → Y.Fn) (l : PtFn Y) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ (U : V.X.Opens) (r : V.G.functionField), x ∈ U ∧
    (∀ z : V.G, V.j z ∈ U → UnitAt z (V.φ (f (V.π z)) ^ m * r)) ∧
    ∀ v e y z yt, Tst V ⊤ p v e y z yt → ⊤ ≤ yt ⁻¹ᵁ U →
      m * l v e y = Real.log (e.w (TrueGeo.valAt z (V.φ (f (below y.1)) ^ m * r)))
def SideData (V : Cover Y) (W : Y.X.Opens) (p : ℕ) {J : Type} (U : J → V.X.Opens) {n r : ℕ}
    (X : J → Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn)
    (f : Fin r → Y.X → Y.Fn) (l : Fin r → PtFn Y) : Prop :=
  (∀ x, (T x).BlockTriangular id ∧ ∀ i, UnitAt x (f i x * T x i i)) ∧
  (∀ a (z : V.G), V.j z ∈ U a → ∀ k i, RegAt z (locM V (X a) T (V.π z) k i)) ∧
  ∀ v e y z yt, Tst V W p v e y z yt → ∀ a, ⊤ ≤ yt ⁻¹ᵁ U a →
    (∃ ν : ℕ → ℝ, (∀ k, k ≤ r → 0 < ν k) ∧
      (∀ i : Fin r, l i v e y = Real.log (e.w (TrueGeo.valAt y.1 (f i (below y.1) * T (below y.1) i i))) +
        Real.log (ν ((i : ℕ) + 1)) - Real.log (ν (i : ℕ))) ∧
      (∀ k (hk : k ≤ r) σ, e.w (colMinor (vals V (X a) T z (below y.1)) k hk σ) ≤ ν k) ∧
      ∀ k (hk : k ≤ r), ∃ σ, e.w (colMinor (vals V (X a) T z (below y.1)) k hk σ) = ν k) ∧
    ∀ b, ⊤ ≤ yt ⁻¹ᵁ U b → ∀ u : Fin r → AlgebraicClosure F, (∀ k, e.w ((vals V (X a) T z (below y.1) *ᵥ u) k) ≤ 1) →
      ∀ k, e.w ((vals V (X b) T z (below y.1) *ᵥ u) k - (vals V (X a) T z (below y.1) *ᵥ u) k) < 1
def Orth (V : Cover Y) (W : Y.X.Opens) (p : ℕ) {J : Type} (U : J → V.X.Opens) {n r s : ℕ}
    (X : J → Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn)
    (X' : J → Matrix (Fin n) (Fin s) V.G.functionField) (T' : Y.X → Matrix (Fin s) (Fin s) Y.Fn) : Prop :=
  ∀ v e y z yt, Tst V W p v e y z yt → ∀ a, ⊤ ≤ yt ⁻¹ᵁ U a →
    ∀ (u : Fin r → AlgebraicClosure F) (u' : Fin s → AlgebraicClosure F),
      (∀ k, e.w ((vals V (X a) T z (below y.1) *ᵥ u) k) ≤ 1) → (∀ k, e.w ((vals V (X' a) T' z (below y.1) *ᵥ u') k) ≤ 1) →
      e.w ((vals V (X a) T z (below y.1) *ᵥ u) ⬝ᵥ (vals V (X' a) T' z (below y.1) *ᵥ u')) < 1
def GoodOn (V : Cover Y) (W : Y.X.Opens) (p : ℕ) (U : V.X.Opens) {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn) (σ : Fin r → Fin n) : Prop :=
  (∀ z : V.G, V.j z ∈ U → ∀ k (hk : k ≤ r), UnitAt z (lead (locM V X T (V.π z)) σ k hk)) ∧
  ∀ v e y z yt, Tst V W p v e y z yt → ⊤ ≤ yt ⁻¹ᵁ U → ∀ k (hk : k ≤ r) σ',
    e.w (colMinor (vals V X T z (below y.1)) k hk σ') ≤ e.w (lead (vals V X T z (below y.1)) σ k hk)
def FrameOn (V : Cover Y) (W : Y.X.Opens) (p : ℕ) (U : V.X.Opens) {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn)
    (f : Fin r → Y.X → Y.Fn) (l : Fin r → PtFn Y) (M : Matrix (Fin n) (Fin r) V.X.functionField)
    (c : Fin r → V.G.functionFieldˣ) (σ : Fin r → Fin n) : Prop :=
  (∀ x ∈ U, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∀ k i, RegAt x (M k i)) ∧ (M.submatrix σ id).det = 1 ∧
  (∀ i (z : V.G), V.j z ∈ U → UnitAt z (V.φ (f i (V.π z)) * c i)) ∧
  ∀ v e y z yt, Tst V W p v e y z yt → ⊤ ≤ yt ⁻¹ᵁ U →
    (∀ i, l i v e y = Real.log (e.w (TrueGeo.valAt z (V.φ (f i (below y.1)) * (c i : V.G.functionField))))) ∧
    ∃ β : Matrix (Fin r) (Fin r) (AlgebraicClosure F), β.BlockTriangular id ∧
      M.map (TrueGeo.valAt (z ≫ V.j)) = vals V X T z (below y.1) * β ∧
      ∀ i, β i i * TrueGeo.valAt z (V.φ (f i (below y.1)) * (c i : V.G.functionField)) =
        TrueGeo.valAt y.1 (f i (below y.1) * T (below y.1) i i)
def PairData {C : CxSt F} {N : ℕ} (A : Fin N → Adl C Y) (p : ℕ) : Prop :=
  ∃ (V : Cover Y) (W : Y.X.Opens) (J : Type) (U : J → V.X.Opens) (r s : ℕ) (h : r + s = N)
    (X : J → Matrix (Fin N) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn)
    (X' : J → Matrix (Fin N) (Fin s) V.G.functionField) (T' : Y.X → Matrix (Fin s) (Fin s) Y.Fn),
    genericPoint Y.X ∈ W ∧ (∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ a, x ∈ U a) ∧
    (∀ i, PowRead V p (genAt (A i).D) (A i).lg) ∧
    SideData V W p U X T (fun i => genAt (A (lo h i)).D) (fun i => (A (lo h i)).lg) ∧
    SideData V W p U X' T' (fun i x => (genAt (A (hi h i)).D x)⁻¹) (fun i v e y => -(A (hi h i)).lg v e y) ∧
    Orth V W p U X T X' T'
abbrev psi (p : ℕ) [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (e : TrueGeo.Ext v) (y : AlgPt Y) :
    Y.X.presheaf.stalk (below y.1) →+* ℂ_[p] :=
  (ioOf p e).comp (Scheme.stalkClosedPointTo y.1).hom
def constM (V : Cover Y) {n m : ℕ} (T : Fin n → Fin m → F) : Matrix (Fin n) (Fin m) V.G.functionField :=
  Matrix.of fun j k => V.φ (algebraMap F Y.Fn (T j k))
end Cover
section Chars
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
def IsLabel (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) {K : Type} [Field K] (y : Sp K ⟶ Xo.XF c) (q : ℕ)
    (lb : Dw.La → (Over.mk y ⟶ Z.oF.t.G)) (ζ : Kˣ) : Prop :=
  IsPrimitiveRoot ζ q ∧ (∀ a b, lb (a + b) = lb a * lb b) ∧ (∀ (o : 𝓞 E) a, lb (o • a) = lb a ≫ Z.oF.t.act.act o) ∧
    (∀ σ : Over.mk y ⟶ Z.oF.t.G, σ ^ q = 1 ↔ ∃ a, lb a = σ) ∧
    ∀ a b, Out.WeilIs Z.oF.t.G Z.oF.t.PP.L (q : ℤ) (lb a) (lb b) (unitOn (ζ ^ Dw.EF a b))
def WeilLab (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) {R K : Type} [CommRing R] [Field K] (io : R →+* K) (x : Sp R ⟶ Z.X)
    (y : Sp K ⟶ Xo.XF c) (q : ℕ) (ch : Dw.La → TorsChar Z.t x q) : Prop :=
  ∃ (lb : Dw.La → (Over.mk y ⟶ Z.oF.t.G)) (ζ : Kˣ), IsLabel Z y q lb ζ ∧
    ∀ a b (w : Over.mk (spMap (algebraMap R R) ≫ x) ⟶ Z.t.G),
      w ^ q = 1 → (lb b).left ≫ Z.m.φ = spMap io ≫ w.left → io ((ch a).χ R w : Rˣ) = (ζ ^ Dw.EF a b : Kˣ)
def LabFam (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) {S : Scheme.{0}} (ρ : S ⟶ Z.X) (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  ∃ ch : Dw.La → ∀ x : Sp ↥(intO ℂ_[p]) ⟶ S, TorsChar Z.t (x ≫ ρ) (p ^ n),
    (∀ x (y : Sp ℂ_[p] ⟶ Xo.XF c), spMap (intO ℂ_[p]).subtype ≫ x ≫ ρ = y ≫ Z.j →
      WeilLab Z (intO ℂ_[p]).subtype (x ≫ ρ) y (p ^ n) fun a => ch a x) ∧
    ∀ (U : S.Opens) (hU : IsAffineOpen U) (g : ℕ) (e : Fin g → (Sp (DualNumber Γ(S, U)) ⟶ Z.t.G.left)),
      IsTanBasis Z.t (R := Γ(S, U)) (hU.fromSpec ≫ ρ) e → ∃ h : Dw.La → Fin g → Γ(S, U),
        ∀ (φ : Γ(S, U) →+* ↥(intO ℂ_[p])) (x : Sp ↥(intO ℂ_[p]) ⟶ S), spMap φ ≫ hU.fromSpec = x →
          ∀ a, DlogIs Z.t p n (ch a x) (fun i => spMap (dualMap φ) ≫ e i) (fun i => φ (h a i))
variable (Dw) in

def pr {K : Type} [CommRing K] (y : K ⊗[ℤ] Dw.La) (a : Dw.La) : K := Dw.EF.baseChange K y (1 ⊗ₜ a)
variable (Dw) in

def IsEigL {K : Type} [CommRing K] (σ : 𝓞 E →+* K) (y : K ⊗[ℤ] Dw.La) : Prop :=
  ∀ o : 𝓞 E, ((LinearMap.lsmul (𝓞 E) Dw.La o).restrictScalars ℤ).baseChange K y = σ o • y
variable (Dw) in

def Isot (p : ℕ) [Fact p.Prime] (n : ℕ) {U : Type} (b : U → ℂ_[p] ⊗[ℤ] Dw.La) : Prop :=
  ∀ u u', (∀ a, ‖pr Dw (b u) a‖ ≤ 1) → (∀ a, ‖pr Dw (b u') a‖ ≤ 1) →
    ‖Dw.EF.baseChange ℂ_[p] (b u) (b u')‖ ≤ (p : ℝ)⁻¹ ^ n
variable (Dw) in

def EigTo {X : Scheme.{0}} (t : SAB H X) {K : Type} [CommRing K] (x : Sp K ⟶ X) {g : ℕ}
    (e : Fin g → (Sp (DualNumber K) ⟶ t.G.left)) (b : (Fin g → K) → K ⊗[ℤ] Dw.La) : Prop :=
  ∀ cf w, IsCombAtG t x e cf w → ∀ σ : 𝓞 E →+* K, GlobalTheory.FlatModel.IsEigG t σ w → IsEigL Dw σ (b cf)
variable (Dw) in

def HTLin {X : Scheme.{0}} (t : SAB H X) (p : ℕ) [Fact p.Prime] (n : ℕ) {R : Type} [CommRing R] (io : R →+* ℂ_[p])
    (x : Sp R ⟶ X) (ch : Dw.La → TorsChar t x (p ^ n)) {g : ℕ} (e : Fin g → (Sp (DualNumber R) ⟶ t.G.left))
    (b : (Fin g → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] ⊗[ℤ] Dw.La) : Prop :=
  (∀ a (h : Fin g → R), DlogIs t p n (ch a) e h → ∀ i, ‖io (h i) - pr Dw (b (Pi.single i 1)) a‖ ≤ (p : ℝ)⁻¹ ^ n) ∧
  EigTo Dw t (spMap io ≫ x) (fun i => spMap (dualMap io) ≫ e i) b ∧ Isot Dw p n b
variable (Dw) in

def PtData (p : ℕ) [Fact p.Prime] (n : ℕ) {g : ℕ} (h : Dw.La → Fin g → ℂ_[p])
    (b : (Fin g → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] ⊗[ℤ] Dw.La) (Λ : Set (Fin g → ℂ_[p])) : Prop :=
  (∀ a i, ‖h a i - pr Dw (b (Pi.single i 1)) a‖ ≤ (p : ℝ)⁻¹ ^ n) ∧ (∀ cf, cf ∈ Λ ↔ ∀ a, ‖pr Dw (b cf) a‖ ≤ 1) ∧
    (∀ cf ∈ Λ, ∀ i, ‖(p : ℂ_[p]) * cf i‖ ≤ 1) ∧ Isot Dw p n b
variable (Dw) in

def CutL {K : Type} [NormedField K] (σ : 𝓞 E →+* K) {M N : ℕ} (a : Fin M → Dw.La) (T : Fin N → Fin M → K) (δ : K) : Prop :=
  (∀ j m, ‖T j m‖ ≤ 1) ∧ ∀ y, IsEigL Dw σ y → ((∀ j, ‖∑ m, T j m * pr Dw y (a m)‖ ≤ 1) ↔ ∀ b, ‖δ * pr Dw y b‖ ≤ 1)
variable (Dw) in

def DualL {K : Type} [CommRing K] (σ' : 𝓞 E →+* K) {M N : ℕ} (a : Fin M → Dw.La) (T S : Fin N → Fin M → K) : Prop :=
  ∀ y y', IsEigL Dw σ' y' →
    ∑ j, (∑ m, T j m * pr Dw y (a m)) * (∑ m, S j m * pr Dw y' (a m)) = -Dw.EF.baseChange K y y'
variable (Dw) in

def CutAll (p : ℕ) [Fact p.Prime] {F : Type} [Field F] (σ : 𝓞 E →+* F) {M N : ℕ} (a : Fin M → Dw.La)
    (T : Fin N → Fin M → F) (κ : ℝ) : Prop :=
  ∀ k : F →+* ℂ_[p], ∃ δ : ℂ_[p], δ ≠ 0 ∧ Real.log ‖δ‖ = -(κ * Real.log p) ∧ CutL Dw (k.comp σ) a (fun j m => k (T j m)) δ
def AlgDef {X : Scheme.{0}} {K : Type} [Field K] (x : Sp K ⟶ X) : Prop :=
  ∃ (L : Type) (_ : Field L) (k : L →+* K) (z : Sp L ⟶ X), (∀ a : L, IsAlgebraic ℤ a) ∧ x = spMap k ≫ z
def PtOnG (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) {p : ℕ} [Fact p.Prime] [StarRing (𝓞 E)] (yb : Sp 𝓞_ℂ_[p] ⟶ Z.X)
    (yy : Sp ℂ_[p] ⟶ Xo.XF c) (P : GlobalTheory.FlatModel.PtP E p) (π : P.G.left ⟶ Z.t.G.left) (ψ : P.A.A.left ⟶ Z.oF.t.G.left) :
    Prop :=
  spMap (algebraMap 𝓞_ℂ_[p] ℂ_[p]) ≫ yb = yy ≫ Z.j ∧ IsGrpPullback P.G Z.t.G yb π ∧
    (∀ a, (P.oG.act a).left ≫ π = π ≫ (Z.t.act.act a).left) ∧ IsGrpPullback P.A.A Z.oF.t.G yy ψ ∧
    ψ ≫ Z.m.φ = P.gen ≫ π ∧ LBIso P.A.L (Z.oF.t.PP.L.pull ψ)
end Chars
section Cut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  (t : SAB H X)
def latCo (p : ℕ) [Fact p.Prime] (x : Sp ℂ_[p] ⟶ X) {g : ℕ} (e : Fin g → (Sp (DualNumber ℂ_[p]) ⟶ t.G.left)) :
    Set (Fin g → ℂ_[p]) :=
  {cf | ∃ w ∈ latHT t p x, IsCombAtG t x e cf w}
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def TriOf (ρ : Y.X ⟶ X) {m : ℕ} (u₀ : Fin m → (Sp (DualNumber Y.Fn) ⟶ t.G.left))
    (f : ∀ y : Y.X, Fin m → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left)) (d : Y.X → Fin m → Y.Fnˣ)
    (T : Y.X → Matrix (Fin m) (Fin m) Y.Fn) : Prop :=
  ∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = d y i ∧ IsCombAtG t (genericPt Y ≫ ρ)
    (fun k => spMap (dualMap (algebraMap (Y.X.presheaf.stalk y) Y.X.functionField)) ≫ f y k) (fun k => T y k i) (u₀ i)
def ChartCo (V : Cover Y) (ρ' : V.X ⟶ X) {U : V.X.Opens} (hU : IsAffineOpen U) {g : ℕ}
    (e : Fin g → (Sp (DualNumber Γ(V.X, U)) ⟶ t.G.left)) {n m : ℕ} (h : Fin n → Fin g → Γ(V.X, U))
    (f : ∀ y : Y.X, Fin m → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left))
    (T : Y.X → Matrix (Fin m) (Fin m) Y.Fn) (P : Matrix (Fin n) (Fin m) V.G.functionField) : Prop :=
  ∀ z : V.G, V.j z ∈ U → ∃ (α : Γ(V.X, U) →+* V.G.presheaf.stalk z) (a : Fin m → Fin g → V.G.presheaf.stalk z),
    spMap α ≫ hU.fromSpec = V.G.fromSpecStalk z ≫ V.j ∧
    (∀ i, IsCombAtG t (spMap α ≫ hU.fromSpec ≫ ρ') (fun k => spMap (dualMap α) ≫ e k) (a i)
      (spMap (dualMap (V.π.stalkMap z).hom) ≫ f (V.π z) i)) ∧
    ∀ j i, locM V P T (V.π z) j i = algebraMap (V.G.presheaf.stalk z) V.G.functionField (∑ k, α (h j k) * a i k)
def CutAt (V : Cover Y) (W : Y.X.Opens) (p : ℕ) [Fact p.Prime] (ρ : Y.X ⟶ X) {J : Type} (U : J → V.X.Opens) {n r : ℕ}
    (f : ∀ y : Y.X, Fin r → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left))
    (P : J → Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn) (κ : ℝ) : Prop :=
  ∀ v e y z yt, Tst V W p v e y z yt → ∀ a, ⊤ ≤ yt ⁻¹ᵁ U a →
    (∃ δ : ℂ_[p], δ ≠ 0 ∧ Real.log ‖δ‖ = -(κ * Real.log p) ∧
      (∀ cf, (vals V (P a) T z (below y.1)).map (ioOf p e) *ᵥ cf = 0 → cf = 0) ∧
      ∀ cf, cf ∈ latCo t p (spMap (psi p e y) ≫ stalkPt Y (below y.1) ≫ ρ)
          (fun i => spMap (dualMap (psi p e y)) ≫ f (below y.1) i) ↔
        ∀ k, ‖((vals V (P a) T z (below y.1)).map (ioOf p e) *ᵥ cf) k‖ ≤ ‖δ‖) ∧
    ∀ b, ⊤ ≤ yt ⁻¹ᵁ U b → ∀ u : Fin r → ℂ_[p],
      (∀ k, ‖((vals V (P a) T z (below y.1)).map (ioOf p e) *ᵥ u) k‖ ≤ 1) →
      ∀ k, ‖((vals V (P b) T z (below y.1)).map (ioOf p e) *ᵥ u) k -
        ((vals V (P a) T z (below y.1)).map (ioOf p e) *ᵥ u) k‖ < 1
def EigFr (p : ℕ) [Fact p.Prime] (ρ : Y.X ⟶ X) {r : ℕ}
    (f : ∀ y : Y.X, Fin r → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left)) (σ : 𝓞 E →+* F) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (e : TrueGeo.Ext v) (y : AlgPt Y),
    IsIndep t (spMap (psi p e y) ≫ stalkPt Y (below y.1) ≫ ρ) (fun i => spMap (dualMap (psi p e y)) ≫ f (below y.1) i) ∧
    ∀ i, IsTanAtG t (spMap (psi p e y) ≫ stalkPt Y (below y.1) ≫ ρ) (spMap (dualMap (psi p e y)) ≫ f (below y.1) i) ∧
      GlobalTheory.FlatModel.IsEigG t (((ioOf p e).comp (algebraMap F (AlgebraicClosure F))).comp σ)
        (spMap (dualMap (psi p e y)) ≫ f (below y.1) i)
end Cut
section Fam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {X : Scheme.{0}} {F : Type} [Field F] [NumberField F] {Y : Var F}
variable (Dw) in

structure Charts (t : SAB H X) (V : Cover Y) (ρ' : V.X ⟶ X) (J : Type) : Type 1 where
  U : J → V.X.Opens
  aff : ∀ a, IsAffineOpen (U a)
  g : J → ℕ
  e : ∀ a, Fin (g a) → (Sp (DualNumber Γ(V.X, U a)) ⟶ t.G.left)
  basis : ∀ a, IsTanBasis t (R := Γ(V.X, U a)) ((aff a).fromSpec ≫ ρ') (e a)
  h : ∀ a, Dw.La → Fin (g a) → Γ(V.X, U a)
def Charts.HTAt {t : SAB H X} {V : Cover Y} {ρ' : V.X ⟶ X} {J : Type} (K : Charts Dw t V ρ' J) (ρ : Y.X ⟶ X) (W : Y.X.Opens)
    (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  ∀ v e y z yt, Tst V W p v e y z yt → ∃ (x : Sp ↥(intO ℂ_[p]) ⟶ X) (ch : Dw.La → TorsChar t x (p ^ n)),
    spMap (intO ℂ_[p]).subtype ≫ x = spMap (psi p e y) ≫ stalkPt Y (below y.1) ≫ ρ ∧
    ∀ a, ⊤ ≤ yt ⁻¹ᵁ K.U a → ∃ (ex : Fin (K.g a) → (Sp (DualNumber ↥(intO ℂ_[p])) ⟶ t.G.left))
      (hx : Dw.La → Fin (K.g a) → ↥(intO ℂ_[p])) (b : (Fin (K.g a) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] ⊗[ℤ] Dw.La),
      IsTanBasis t x ex ∧ (∀ o, DlogIs t p n (ch o) ex (hx o)) ∧
      PtData Dw p n (fun o i => (hx o i : ℂ_[p])) b (latCo t p (spMap (intO ℂ_[p]).subtype ≫ x)
        fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ ex i) ∧
      EigTo Dw t (spMap (intO ℂ_[p]).subtype ≫ x) (fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ ex i) b ∧
      ∀ (M m : ℕ) (o : Fin M → Dw.La) (f : ∀ y : Y.X, Fin m → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left))
        (T : Y.X → Matrix (Fin m) (Fin m) Y.Fn) (P : Matrix (Fin M) (Fin m) V.G.functionField),
        ChartCo t V ρ' (K.aff a) (K.e a) (fun j => K.h a (o j)) f T P → ∃ A : Fin m → Fin (K.g a) → ℂ_[p],
          (∀ i, IsCombAtG t (spMap (intO ℂ_[p]).subtype ≫ x) (fun k => spMap (dualMap (intO ℂ_[p]).subtype) ≫ ex k) (A i)
            (spMap (dualMap (psi p e y)) ≫ f (below y.1) i)) ∧
          ∀ (N : ℕ) (S : Fin N → Fin M → F), (vals V (constM V S * P) T z (below y.1)).map (ioOf p e) =
            covMat (fun j k => ioOf p e (algebraMap F (AlgebraicClosure F) (S j k))) (fun j k => (hx (o j) k : ℂ_[p])) A
end Fam
end GlobalTheory.RootFrame
end


