-- Prove2me | Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:03:16.290057+00:00
-- url     : https://prove2.me/theorems/5ba36a4a-72a4-585c-b5fe-b9f3003206ef
-- title:
--   Is Weil Char
-- statement:
--   Definitions and structural lemmas for Is Weil Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsWeilChar.lean

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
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
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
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
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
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
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
namespace GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
section Defs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X X₀ : Scheme.{0}}
  {t : SAB H X} (t₀ : SAB H X₀) (φ : t₀.G.left ⟶ t.G.left)
def Gens {O : Type} [CommRing O] {x : Sp O ⟶ X} {q N : ℕ} (c : Fin N → TorsChar t x q) : Prop :=
  ∀ c' : TorsChar t x q, ∃ n : Fin N → ℕ, ∀ (B : Type) [CommRing B] [Algebra O B] [Module.Finite O B]
    (w : Over.mk (spMap (algebraMap O B) ≫ x) ⟶ t.G), w ^ q = 1 → c'.χ B w = ∏ m, (c m).χ B w ^ n m
def Isotropic {p : ℕ} [Fact p.Prime] {x : Sp ↥(intO ℂ_[p]) ⟶ X} {N : ℕ} (c : Fin N → TorsChar t x (p ^ 2))
    (J : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  ∀ (g : ℕ) (e : Fin g → (Sp (DualNumber ↥(intO ℂ_[p])) ⟶ t.G.left)) (h : Fin N → Fin g → ↥(intO ℂ_[p])),
    IsTanBasis t x e → (∀ m, DlogIs t p 2 (c m) e (h m)) → ∀ a a' : Fin g → ℂ_[p],
    (∀ i, ‖(p : ℂ_[p]) * a i‖ ≤ 1) → (∀ i, ‖(p : ℂ_[p]) * a' i‖ ≤ 1) →
    (∀ m, ‖∑ i, (h m i : ℂ_[p]) * a i‖ ≤ 1) → (∀ m, ‖∑ i, (h m i : ℂ_[p]) * a' i‖ ≤ 1) →
    ‖∑ m, ∑ m', (J m m' : ℂ_[p]) * ((∑ i, (h m i : ℂ_[p]) * a i) * ∑ i, (h m' i : ℂ_[p]) * a' i)‖ < 1
def IsGram {k : Type} [CommRing k] {x : Sp k ⟶ X₀} (q : ℕ) {N : ℕ} (s : Fin N → (Over.mk x ⟶ t₀.G)) (ζ : kˣ)
    (B : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  (∀ m, s m ^ q = 1) ∧ ∀ m m', Out.WeilIs t₀.G t₀.PP.L (q : ℤ) (s m) (s m') (unitOn (ζ ^ B m m'))
def IsWeilHom {K : Type} [Field K] {ξ₀ : Sp K ⟶ X₀} {ξ : Sp K ⟶ X} {q : ℕ} (s : Over.mk ξ₀ ⟶ t₀.G)
    (χ : TorsK t ξ q →* Kˣ) : Prop :=
  ∀ (k : TorsK t ξ q) (a : Over.mk ξ₀ ⟶ t₀.G), a.left ≫ φ = k.1.left →
    Out.WeilIs t₀.G t₀.PP.L (q : ℤ) a s (unitOn (χ k))
def IsWeilChar {p : ℕ} [Fact p.Prime] {z : Sp ↥(intO ℂ_[p]) ⟶ X} {yy : Sp ℂ_[p] ⟶ X₀} {q : ℕ}
    (s : Over.mk yy ⟶ t₀.G) (c : TorsChar t z q) : Prop :=
  ∀ (w : Over.mk (spMap (algebraMap ↥(intO ℂ_[p]) ↥(intO ℂ_[p])) ≫ z) ⟶ t.G) (a : Over.mk yy ⟶ t₀.G), w ^ q = 1 →
    a.left ≫ φ = spMap (intO ℂ_[p]).subtype ≫ w.left →
    Out.WeilIs t₀.G t₀.PP.L (q : ℤ) a s (unitOn (Units.map (intO ℂ_[p]).subtype.toMonoidHom (c.χ _ w)))
def HasPoint {p : ℕ} [Fact p.Prime] (z : Sp ↥(intO ℂ_[p]) ⟶ X) (yy : Sp ℂ_[p] ⟶ X₀) : Prop :=
  ∃ (v : Valuation ℂ_[p] ℝ≥0) (Λ : Type) (_ : CommRing Λ) (_ : StarRing Λ) (P : GlobalTheory.HTLat.Point p v ↥(intO ℂ_[p]) Λ)
    (π : P.G.left ⟶ t.G.left) (ψ : P.A.A.left ⟶ t₀.G.left), IsGrpPullback P.G t.G z π ∧ IsGrpPullback P.A.A t₀.G yy ψ ∧
    ψ ≫ φ = P.gen ≫ π ∧ LBIso P.A.L (t₀.PP.L.pull ψ)
def ChartDlog {S : Scheme.{0}} {ρ : S ⟶ X} {p : ℕ} [Fact p.Prime] {N : ℕ}
    (c : Fin N → ∀ y : Sp ↥(intO ℂ_[p]) ⟶ S, TorsChar t (y ≫ ρ) (p ^ 2)) {U : S.Opens} (hU : IsAffineOpen U) {g : ℕ}
    (e : Fin g → (Sp (DualNumber Γ(S, U)) ⟶ t.G.left)) (h : Fin N → Fin g → Γ(S, U)) : Prop :=
  ∀ (x : Γ(S, U) →+* ↥(intO ℂ_[p])) (y : Sp ↥(intO ℂ_[p]) ⟶ S), spMap x ≫ hU.fromSpec = y →
    ∀ j, DlogIs t p 2 (c j y) (fun i => spMap (dualMap x) ≫ e i) (fun i => x (h j i))
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def ChartVal (V : Cover Y) (ρ' : V.X ⟶ X) {m N : ℕ}
    (f : ∀ y : Y.X, Fin m → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left)) (T : Y.X → Matrix (Fin m) (Fin m) Y.Fn)
    {U : V.X.Opens} (hU : IsAffineOpen U) {g : ℕ} (e : Fin g → (Sp (DualNumber Γ(V.X, U)) ⟶ t.G.left))
    (h : Fin N → Fin g → Γ(V.X, U)) (M : Matrix (Fin N) (Fin m) V.G.functionField) : Prop :=
  ∀ z : V.G, V.j z ∈ U → ∃ (α : Γ(V.X, U) →+* V.G.presheaf.stalk z) (a : Fin m → Fin g → V.G.presheaf.stalk z),
    spMap α ≫ hU.fromSpec = V.G.fromSpecStalk z ≫ V.j ∧
    (∀ l, IsCombAtG t (spMap α ≫ hU.fromSpec ≫ ρ') (fun i => spMap (dualMap α) ≫ e i) (a l)
      (spMap (dualMap (V.π.stalkMap z).hom) ≫ f (V.π z) l)) ∧
    ∀ r l, (M * ((T (V.π z)).map V.φ)⁻¹) r l =
      algebraMap (V.G.presheaf.stalk z) V.G.functionField (∑ i, α (h r i) * a l i)
variable (t) in

def wedgeNorm {p : ℕ} [Fact p.Prime] (x : Sp ℂ_[p] ⟶ X) {m : ℕ} (u : Fin m → (Sp (DualNumber ℂ_[p]) ⟶ t.G.left))
    (k : ℕ) : ℝ :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin m => (l : ℕ) < k), GlobalTheory.ShFam.Pad.grNorm t x (latHT t p x) u l
end Defs
def Clauses {K : Type} [Field K] (w : K → ℝ) {g : ℕ} (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (ν : ℕ → ℝ)
    (M M' : Matrix (Fin (g + g)) (Fin g) K) : Prop :=
  (∀ (k : ℕ) (hk : k ≤ g) (σ : Fin k → Fin (g + g)), w (minorAt M k hk σ) ≤ ν k) ∧
  (∀ (k : ℕ) (hk : k ≤ g), ∃ σ : Fin k → Fin (g + g), w (minorAt M k hk σ) = ν k) ∧
  (∀ u u' : Fin g → K, (∀ r, w (M.mulVec u r) ≤ 1) → (∀ r, w (M.mulVec u' r) ≤ 1) →
    w (dotProduct (M.mulVec u) ((J.map (Int.castRingHom K)).mulVec (M.mulVec u'))) < 1) ∧
  ∀ u : Fin g → K, (∀ r, w (M.mulVec u r) ≤ 1) → ∀ r, w (M'.mulVec u r - M.mulVec u r) < 1
def GramSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)
    (K : Type) [Field K] [CharZero K] (ξ₀ : Sp K ⟶ Xo.XF c) (q : ℕ), q ≠ 0 → (∃ ζ : K, IsPrimitiveRoot ζ q) →
    SplitK Z.t (ξ₀ ≫ Z.j) q → ∀ N : ℕ, N = Module.finrank ℤ Dw.La →
    ∃ (s : Fin N → (Over.mk ξ₀ ⟶ Z.oF.t.G)) (ζ : Kˣ) (B : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveRoot ζ q ∧ IsUnit B.det ∧
      IsGram Z.oF.t q s ζ B ∧ ∀ a : Over.mk ξ₀ ⟶ Z.oF.t.G, a ^ q = 1 → ∃ n : Fin N → ℕ, a = ∏ m, s m ^ n m
def HomSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)
    (K : Type) [Field K] (ξ₀ : Sp K ⟶ Xo.XF c) (ξ : Sp K ⟶ Z.X), ξ₀ ≫ Z.j = ξ → ∀ q : ℕ, q ≠ 0 →
    ∀ (N : ℕ) (s : Fin N → (Over.mk ξ₀ ⟶ Z.oF.t.G)) (ζ : Kˣ) (B : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveRoot ζ q →
    IsUnit B.det → IsGram Z.oF.t q s ζ B → (∀ a : Over.mk ξ₀ ⟶ Z.oF.t.G, a ^ q = 1 → ∃ n : Fin N → ℕ, a = ∏ m, s m ^ n m) →
    ∃ χ : Fin N → (TorsK Z.t ξ q →* Kˣ), (∀ m, IsWeilHom Z.oF.t Z.m.φ (s m) (χ m)) ∧
      ∀ χ' : TorsK Z.t ξ q →* Kˣ, ∃ n : Fin N → ℕ, χ' = ∏ m, χ m ^ n m
def ExtSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)
    (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (x₀ : Sp R ⟶ Xo.XF c) (ξ₀ : Sp K ⟶ Xo.XF c), spMap (algebraMap R K) ≫ x₀ = ξ₀ → ∀ q : ℕ, q ≠ 0 →
    ∀ s : Over.mk ξ₀ ⟶ Z.oF.t.G, s ^ q = 1 →
    ∃ s' : Over.mk x₀ ⟶ Z.oF.t.G, s' ^ q = 1 ∧ spMap (algebraMap R K) ≫ s'.left = s.left
def SpecSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)
    (R K k : Type) [CommRing R] [CommRing K] [CommRing k] (u : R →+* K) (ψ : R →+* k), Function.Injective u →
    ∀ (x₀ : Sp R ⟶ Xo.XF c) (ξ₀ : Sp K ⟶ Xo.XF c) (y₀ : Sp k ⟶ Xo.XF c) (q : ℕ), q ≠ 0 →
    ∀ (a b : Over.mk x₀ ⟶ Z.oF.t.G) (a₁ b₁ : Over.mk ξ₀ ⟶ Z.oF.t.G) (a₂ b₂ : Over.mk y₀ ⟶ Z.oF.t.G),
    a ^ q = 1 → b ^ q = 1 → a₁.left = spMap u ≫ a.left → b₁.left = spMap u ≫ b.left →
    a₂.left = spMap ψ ≫ a.left → b₂.left = spMap ψ ≫ b.left → ∀ r : Rˣ,
    Out.WeilIs Z.oF.t.G Z.oF.t.PP.L (q : ℤ) a₁ b₁ (unitOn (Units.map u.toMonoidHom r)) →
    Out.WeilIs Z.oF.t.G Z.oF.t.PP.L (q : ℤ) a₂ b₂ (unitOn (Units.map ψ.toMonoidHom r))
def CharSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) [IsLocallyNoetherian Z.X]
    (K : Type) [Field K] [CharZero K] (ξ₀ : Sp K ⟶ Xo.XF c) (ξ : Sp K ⟶ Z.X), ξ₀ ≫ Z.j = ξ → ∀ q : ℕ, q ≠ 0 →
    (∃ ζ : K, IsPrimitiveRoot ζ q) → SplitK Z.t ξ q →
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R] [Algebra R K] [IsFractionRing R K]
    (x : Sp R ⟶ Z.X), spMap (algebraMap R K) ≫ x = ξ →
    ∀ (R' : Type) [CommRing R'] (r : R →+* R') (u : R' →+* K) (x₀ : Sp R' ⟶ Xo.XF c), Function.Injective u →
    u.comp r = algebraMap R K → x₀ ≫ Z.j = spMap r ≫ x → spMap u ≫ x₀ = ξ₀ →
    ∀ (p : ℕ) [Fact p.Prime] (ψ : R →+* ↥(intO ℂ_[p])) (ψ' : R' →+* ℂ_[p]) (z : Sp ↥(intO ℂ_[p]) ⟶ Z.X)
    (yy : Sp ℂ_[p] ⟶ Xo.XF c), IsLocalHom ψ → ψ'.comp r = (intO ℂ_[p]).subtype.comp ψ → spMap ψ ≫ x = z →
    spMap ψ' ≫ x₀ = yy → ∀ (s : Over.mk ξ₀ ⟶ Z.oF.t.G) (s' : Over.mk x₀ ⟶ Z.oF.t.G) (s'' : Over.mk yy ⟶ Z.oF.t.G),
    s' ^ q = 1 → s.left = spMap u ≫ s'.left → s''.left = spMap ψ' ≫ s'.left →
    ∀ (χ : TorsK Z.t ξ q →* Kˣ) (ch : TorsChar Z.t z q), IsWeilHom Z.oF.t Z.m.φ s χ →
    InducedBy χ x (algebraMap R K) ψ ch → IsWeilChar Z.oF.t Z.m.φ s'' ch
def GensSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) [IsLocallyNoetherian X] (t : SAB H X) (K : Type) [Field K] [CharZero K]
    (ξ : Sp K ⟶ X) (q : ℕ), q ≠ 0 → (∃ ζ : K, IsPrimitiveRoot ζ q) → SplitK t ξ q →
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R] [Algebra R K] [IsFractionRing R K]
    (x : Sp R ⟶ X), spMap (algebraMap R K) ≫ x = ξ →
    ∀ (p : ℕ) [Fact p.Prime] (ψ : R →+* ↥(intO ℂ_[p])) (z : Sp ↥(intO ℂ_[p]) ⟶ X), IsLocalHom ψ → spMap ψ ≫ x = z →
    ∀ (N : ℕ) (χ : Fin N → (TorsK t ξ q →* Kˣ)) (ch : Fin N → TorsChar t z q),
    (∀ χ' : TorsK t ξ q →* Kˣ, ∃ n : Fin N → ℕ, χ' = ∏ m, χ m ^ n m) →
    (∀ m, InducedBy (χ m) x (algebraMap R K) ψ (ch m)) → Gens ch
def LiftSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F))
    (R k : Type) [CommRing R] [IsLocalRing R] [Field k] (ψ : R →+* k), IsLocalHom ψ → ∀ (x : Sp R ⟶ Z.X)
    (yy : Sp k ⟶ Xo.XF c), spMap ψ ≫ x = yy ≫ Z.j → ∃ x₀ : Sp R ⟶ Xo.XF c, x₀ ≫ Z.j = x
def IntSt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ¬ IsUnit (p : ↥(intO ℂ_[p])) ∧ IsAdicComplete (Ideal.span {(p : ↥(intO ℂ_[p]))}) ↥(intO ℂ_[p]) ∧
    HenselianLocalRing ↥(intO ℂ_[p]) ∧ (Valued.v : Valuation ℂ_[p] ℝ≥0).Integers ↥(intO ℂ_[p]) ∧
    Nonempty (ℤ_[p] →+* ↥(intO ℂ_[p]))
def PointSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)), 1 ≤ Dw.p + Dw.q →
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (k : K →+* ℂ_[p]) (z₀ : Sp K ⟶ Xo.XF c), (∀ a : K, IsAlgebraic ℤ a) →
    ∀ (z : Sp ↥(intO ℂ_[p]) ⟶ Z.X) (yy : Sp ℂ_[p] ⟶ Xo.XF c), spMap k ≫ z₀ = yy →
    spMap (intO ℂ_[p]).subtype ≫ z = yy ≫ Z.j → HasPoint Z.oF.t Z.m.φ z yy
def LinSt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] ℂ_[p]], (∀ x : ℤ_[p], ‖algebraMap ℤ_[p] ℂ_[p] x‖ ≤ 1) →
    ∀ (T : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (N : ℕ),
    Module.finrank ℤ_[p] T = N → ∀ (e : LinearMap.BilinForm ℤ_[p] T) (s : Fin N → T) (u : ℤ_[p]ˣ)
    (B J : Matrix (Fin N) (Fin N) ℤ), B.transpose * J = 1 → (∀ m m', (p : ℤ_[p]) ∣ e (s m) (s m') - u * (B m m' : ℤ_[p])) →
    ∀ (b b' : ℂ_[p] ⊗[ℤ_[p]] T), e.baseChange ℂ_[p] b b' = 0 → ∀ β β' : Fin N → ℂ_[p], (∀ m, ‖β m‖ ≤ 1) →
    (∀ m, ‖β' m‖ ≤ 1) → (∀ m, ‖β m - e.baseChange ℂ_[p] b (1 ⊗ₜ s m)‖ < 1) →
    (∀ m, ‖β' m - e.baseChange ℂ_[p] b' (1 ⊗ₜ s m)‖ < 1) → ‖∑ m, ∑ m', (J m m' : ℂ_[p]) * (β m * β' m')‖ < 1
def IsoSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)
    (p : ℕ) [Fact p.Prime] (z : Sp ↥(intO ℂ_[p]) ⟶ Z.X) (yy : Sp ℂ_[p] ⟶ Xo.XF c), HasPoint Z.oF.t Z.m.φ z yy →
    ∀ N : ℕ, N = Module.finrank ℤ Dw.La → ∀ (s : Fin N → (Over.mk yy ⟶ Z.oF.t.G)) (ζ : ℂ_[p]ˣ)
    (B J : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveRoot ζ (p ^ 2) → B.transpose * J = 1 → IsGram Z.oF.t (p ^ 2) s ζ B →
    ∀ ch : Fin N → TorsChar Z.t z (p ^ 2), (∀ m, IsWeilChar Z.oF.t Z.m.φ (s m) (ch m)) → Isotropic ch J
def FullSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) (t : SAB H X)
    (p : ℕ) [Fact p.Prime] (x : Sp ↥(intO ℂ_[p]) ⟶ X) (N : ℕ) (c : Fin N → TorsChar t x (p ^ 2)), Gens c →
    ∃ (N' : ℕ) (c' : Fin N' → TorsChar t x (p ^ 2)) (n : Fin N' → Fin N → ℕ) (k : Fin N → Fin N'),
      (∀ c₀ : TorsChar t x (p ^ 2), ∃ j, Agree c₀ (c' j)) ∧ (∀ m, n (k m) = Pi.single m 1) ∧
      ∀ (g : ℕ) (e : Fin g → (Sp (DualNumber ↥(intO ℂ_[p])) ⟶ t.G.left)) (h : Fin N → Fin g → ↥(intO ℂ_[p])),
        (∀ i, IsTanAtG t x (e i)) → (∀ m, DlogIs t p 2 (c m) e (h m)) →
        ∀ j, DlogIs t p 2 (c' j) e fun i => ∑ m, (n j m : ↥(intO ℂ_[p])) * h m i
def PtSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) [IsLocallyNoetherian X] (t : SAB H X),
    X.IsSeparated → ∀ (p : ℕ) [Fact p.Prime] (x : Sp ↥(intO ℂ_[p]) ⟶ X) (n n' : ℕ)
    (e : Fin n → (Sp (DualNumber ↥(intO ℂ_[p])) ⟶ t.G.left)) (e' : Fin n' → (Sp (DualNumber ↥(intO ℂ_[p])) ⟶ t.G.left)),
    IsTanBasis t x e → IsTanBasis t x e' → ∀ (g : ℕ) (c : Fin (g + g) → TorsChar t x (p ^ 2))
    (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (h : Fin (g + g) → Fin n → ↥(intO ℂ_[p]))
    (h' : Fin (g + g) → Fin n' → ↥(intO ℂ_[p])), Gens c → Isotropic c J → (∀ j, DlogIs t p 2 (c j) e (h j)) →
    (∀ j, DlogIs t p 2 (c j) e' (h' j)) → ∀ (u : Fin g → (Sp (DualNumber ℂ_[p]) ⟶ t.G.left)) (a : Fin g → Fin n → ℂ_[p])
    (a' : Fin g → Fin n' → ℂ_[p]), LinearIndependent ℂ_[p] a →
    (∀ l, IsCombAtG t (spMap (intO ℂ_[p]).subtype ≫ x) (fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ e i) (a l) (u l)) →
    (∀ l, IsCombAtG t (spMap (intO ℂ_[p]).subtype ≫ x) (fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ e' i) (a' l) (u l)) →
    (∀ k, 0 < wedgeNorm t (spMap (intO ℂ_[p]).subtype ≫ x) u k) ∧
    Clauses (fun b : ℂ_[p] => ‖b‖) J (wedgeNorm t (spMap (intO ℂ_[p]).subtype ≫ x) u)
      (Matrix.of fun r l => ∑ i, (h r i : ℂ_[p]) * a l i) (Matrix.of fun r l => ∑ i, (h' r i : ℂ_[p]) * a' l i)
def ConvSt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (ε : GlobalTheory.TrueGeo.Ext v) [Fact (resP v).Prime] (g : ℕ)
    (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (ν : ℕ → ℝ) (M M' : Matrix (Fin (g + g)) (Fin g) (AlgebraicClosure F)),
    (∀ k, 0 < ν k) → Clauses (fun b : ℂ_[resP v] => ‖b‖) J ν (M.map (ioOf (resP v) ε)) (M'.map (ioOf (resP v) ε)) →
    Clauses (fun b => ε.w b) J (fun k => Real.exp ((-Real.log (ε.w (resP v)) / Real.log (resP v)) * Real.log (ν k))) M M'
def ChartSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) (t : SAB H X)
    (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (ρ' : V.X ⟶ X) (ρ : Y.X ⟶ X), V.j ≫ ρ' = V.π ≫ ρ →
    ∀ (m : ℕ) (u₀ : Fin m → (Sp (DualNumber Y.Fn) ⟶ t.G.left))
    (f : ∀ y : Y.X, Fin m → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left)) (T : Y.X → Matrix (Fin m) (Fin m) Y.Fn),
    (∀ y l, IsTanAtG t (GlobalTheory.ShFam.stalkPt Y y ≫ ρ) (f y l)) → (∀ y, IsUnit (T y).det) →
    (∀ y i, IsCombAtG t (GlobalTheory.ShFam.genericPt Y ≫ ρ)
      (fun k => spMap (dualMap (algebraMap (Y.X.presheaf.stalk y) Y.X.functionField)) ≫ f y k) (fun k => T y k i) (u₀ i)) →
    ∀ (U : V.X.Opens) (hU : IsAffineOpen U) (g : ℕ) (e : Fin g → (Sp (DualNumber Γ(V.X, U)) ⟶ t.G.left)),
    IsTanBasis t (hU.fromSpec ≫ ρ') e → ∀ (N : ℕ) (h : Fin N → Fin g → Γ(V.X, U)),
    ∃ M : Matrix (Fin N) (Fin m) V.G.functionField, ChartVal V ρ' f T hU e h M
def TestSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) [IsLocallyNoetherian X] (t : SAB H X),
    X.IsSeparated → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (ρ' : V.X ⟶ X) (ρ : Y.X ⟶ X),
    V.j ≫ ρ' = V.π ≫ ρ → ∀ (g : ℕ) (f : ∀ y : Y.X, Fin g → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left))
    (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn),
    (∀ y (K : Type) [Field K] (ψ : Y.X.presheaf.stalk y →+* K),
      IsIndep t (spMap ψ ≫ GlobalTheory.ShFam.stalkPt Y y ≫ ρ) (fun l => spMap (dualMap ψ) ≫ f y l)) →
    ∀ (v : HeightOneSpectrum (𝓞 F)) [Fact (resP v).Prime]
    (c : Fin (g + g) → ∀ y : Sp ↥(intO ℂ_[resP v]) ⟶ V.X, TorsChar t (y ≫ ρ') (resP v ^ 2))
    (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ), (∀ y, Gens fun m => c m y) →
    ∀ (U U' : V.X.Opens) (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (n n' : ℕ)
    (e : Fin n → (Sp (DualNumber Γ(V.X, U)) ⟶ t.G.left)) (e' : Fin n' → (Sp (DualNumber Γ(V.X, U')) ⟶ t.G.left))
    (h : Fin (g + g) → Fin n → Γ(V.X, U)) (h' : Fin (g + g) → Fin n' → Γ(V.X, U'))
    (M M' : Matrix (Fin (g + g)) (Fin g) V.G.functionField),
    IsTanBasis t (hU.fromSpec ≫ ρ') e → IsTanBasis t (hU'.fromSpec ≫ ρ') e' → ChartDlog c hU e h → ChartDlog c hU' e' h' →
    ChartVal V ρ' f T hU e h M → ChartVal V ρ' f T hU' e' h' M' →
    ∀ (ε : GlobalTheory.TrueGeo.Ext v) (y : AlgPt Y) (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp ε.O ⟶ V.X), z ≫ V.π = y.1 →
    spMap ε.O.subtype ≫ yt = z ≫ V.j → ⊤ ≤ yt ⁻¹ᵁ U → ⊤ ≤ yt ⁻¹ᵁ U' →
    (∀ yO : Sp ↥(intO ℂ_[resP v]) ⟶ V.X, spMap (intO ℂ_[resP v]).subtype ≫ yO = spMap (ioOf (resP v) ε) ≫ z ≫ V.j →
      Isotropic (fun m => c m yO) J) →
    ∀ ψ : Y.X.presheaf.stalk (below y.1) →+* ℂ_[resP v], ψ = (ioOf (resP v) ε).comp (Scheme.stalkClosedPointTo y.1).hom →
    (∀ k, 0 < wedgeNorm t (spMap ψ ≫ GlobalTheory.ShFam.stalkPt Y (below y.1) ≫ ρ) (fun l => spMap (dualMap ψ) ≫ f (below y.1) l) k) ∧
    Clauses (fun b : ℂ_[resP v] => ‖b‖) J
      (wedgeNorm t (spMap ψ ≫ GlobalTheory.ShFam.stalkPt Y (below y.1) ≫ ρ) fun l => spMap (dualMap ψ) ≫ f (below y.1) l)
      ((valMat V M (T (below y.1)) z).map (ioOf (resP v) ε)) ((valMat V M' (T (below y.1)) z).map (ioOf (resP v) ε))
def BundleSt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (n : ℕ) (Δ : Fin n → Y.Dv) (φ : Fin n → PtFn Y),
    (∃ M : GlobalTheory.TrueGeo.Model Y, ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.X) → (∀ i, FromModel Y (Δ i) (eqn (Δ i)) (φ i)) →
    ∃ (V₀ : Cover Y) (m : ℕ), 0 < m ∧ ∀ (V : Cover Y) (a : V.X ⟶ V₀.X) (b : V.G ⟶ V₀.G), a ≫ V₀.p = V.p →
      V.j ≫ a = b ≫ V₀.j → b ≫ V₀.π = V.π → b (genericPoint V.G) = genericPoint V₀.G →
      ∃ L : Fin n → LB V.X, ∀ i, (L i).IsLB ∧
        ∀ p : ℕ, NormsAt V (L i) p ⊤ (fun y => genAt (Δ i) y ^ m) fun v e y => m * φ i v e y
end GlobalTheory.HalfGeo


