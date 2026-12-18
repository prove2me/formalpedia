-- Prove2me | Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T06:45:14.993888+00:00
-- url     : https://prove2.me/theorems/1fbbd3d9-6692-5fec-bac1-2613eecae3c6
-- title:
--   Vert Cmp
-- statement:
--   Definitions and structural lemmas for Vert Cmp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/VertCmp.lean

import Mathlib
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymOf
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_DRFlag_IntStep_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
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
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_LineNorm_Glue_IsChart_pull
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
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
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_comp
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_6a.hex_69.Thm_GlobalTheory_TrueGeo_ArUniq_Reads_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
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
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_8f.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticOffDiagonalBounds_coord
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
namespace GlobalTheory.VertCmp
section Deg
variable (p : ℕ) [Fact p.Prime] {X : Scheme.{0}} {d : ℕ}
def IsDeg (N : Fin d → LB X) (z : X) (a : ℤ) : Prop :=
  ∃ (Z : Scheme.{0}) (i : Z ⟶ X) (_ : IsClosedImmersion i) (_ : IsIntegral Z) (_ : Algebra (ZMod p) Γ(Z, ⊤)),
    i (genericPoint Z) = z ∧ topologicalKrullDim Z = d ∧ a = interNum (ZMod p) (structureModule Z) fun j => (N j).pull i
open Classical in

def pdeg (N : Fin d → LB X) (z : X) : ℤ := if h : ∃ a, IsDeg p N z a then h.choose else 0
end Deg
section Local
variable {F : Type} [Field F] [NumberField F]
def placeDeg (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  (eWL F v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) / Real.log (p : ℝ)
def resDeg (O : Type) [CommRing O] [IsLocalRing O] (p : ℕ) [CharP (ResidueField O) p] : ℕ :=
  letI := ZMod.algebra (ResidueField O) p
  Module.finrank (ZMod p) (ResidueField O)
def IsUp (v : HeightOneSpectrum (𝓞 F)) {F' : Type} [Field F'] (ε : F →+* F') (O : ValuationSubring F')
    (b : 𝓞 F →+* O) : Prop :=
  (∀ x : 𝓞 F, ((b x : O) : F') = ε (x : F)) ∧ ∀ x : 𝓞 F, x ∈ v.asIdeal ↔ b x ∈ maximalIdeal O
def lam {C : CxSt F} {Y : Var F} (A : Adl C Y) (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y) : ℝ :=
  A.lg v e y + Real.log (e.w (valAt y.1 (eqn A.D (below y.1) : Y.Fn)))
def GReads {Y : Var F} (Q : TrueGeo.Model Y) [IsIntegral Q.X] (v : HeightOneSpectrum (𝓞 F)) (L : LB Q.X)
    (s : L.ι → Q.X.functionFieldˣ) (l : Ext v → AlgPt Y → ℝ) : Prop :=
  IsRatSec L s ∧ ∃ W : Y.X.Opens, genericPoint Y.X ∈ W ∧
    ∀ (e : Ext v) (y : AlgPt Y) (yt : Sp e.O ⟶ Q.X) (i : L.ι), below y.1 ∈ W → spMap e.O.subtype ≫ yt = y.1 ≫ Q.j →
      ⊤ ≤ yt ⁻¹ᵁ L.U i → UnitAt (below (y.1 ≫ Q.j)) (s i : Q.X.functionField) ∧
        Real.log (e.w (valAt (y.1 ≫ Q.j) (s i : Q.X.functionField))) = l e y
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def cst (B : Vert.Model O) : O →+* B.X.functionField :=
  (fnOf (⊤ : B.X.Opens) (TopologicalSpace.Opens.mem_top _)).comp (algebraMap O Γ(B.X, ⊤))
structure Match (Y : Var F) (b : 𝓞 F →+* O) (B : Vert.Model O) : Type where

  U : B.X.Opens

  mem : genericPoint B.X ∈ U

  h : U.toScheme ⟶ Y.X

  h_str : h ≫ Y.str ≫ spMap (algebraMap (𝓞 F) F) = U.ι ≫ B.str ≫ spMap b

  φ : Y.Fn →+* B.X.functionField

  φ_spec : U.fromSpecStalkOfMem _ mem ≫ h = spMap φ ≫ Y.X.fromSpecStalk (genericPoint Y.X)
variable {Y : Var F} {b : 𝓞 F →+* O}
def Reads {B : Vert.Model O} (μ : Match Y b B) (v : HeightOneSpectrum (𝓞 F)) (L : LB B.X)
    (s : L.ι → B.X.functionFieldˣ) (l : Ext v → AlgPt Y → ℝ) : Prop :=
  IsRatSec L s ∧ ∃ W : Y.X.Opens, genericPoint Y.X ∈ W ∧
    ∀ (e : Ext v) (y : AlgPt Y) (z : Sp (AlgebraicClosure F) ⟶ μ.U.toScheme) (zt : Sp e.O ⟶ B.X) (i : L.ι),
      below y.1 ∈ W → z ≫ μ.h = y.1 → spMap e.O.subtype ≫ zt = z ≫ μ.U.ι → ⊤ ≤ zt ⁻¹ᵁ L.U i →
      UnitAt (below (z ≫ μ.U.ι)) (s i : B.X.functionField) ∧
        Real.log (e.w (valAt (z ≫ μ.U.ι) (s i : B.X.functionField))) = l e y
def IsSecOf {B : Vert.Model O} (P : VertDiv B) (s : P.M.ι → B.X.functionFieldˣ) : Prop :=
  ∀ (i : P.M.ι) (h : genericPoint B.X ∈ B.gen ⊓ P.M.U i), (s i : B.X.functionField) = fnOf _ h (GlobalTheory.LB.coord P.t i)
def Extends {B : Vert.Model O} (μ : Match Y b B) (Q : TrueGeo.Model Y) (g : B.X ⟶ Q.X) : Prop :=
  μ.U.ι ≫ g = μ.h ≫ Q.j ∧ g ≫ Q.p = B.str ≫ spMap b
end Local
def Count {F F' : Type} [Field F] [NumberField F] [Field F'] {O : ValuationSubring F'} [IsDiscreteValuationRing O]
    {Y : Var F} {b : 𝓞 F →+* O} {J : Type} {B : J → Vert.Model O} (μ : ∀ j, Match Y b (B j)) (ε : F →+* F')
    (σ : F' →+* ℂ) (n : ℕ) : Prop :=
  ∀ ι : Y.Fn →+* ℂ, ι.comp (algebraMap F Y.Fn) = σ.comp ε →
    Nat.card {q : Σ j, ((B j).X.functionField →+* ℂ) //
      q.2.comp (μ q.1).φ = ι ∧ q.2.comp (cst (B q.1)) = σ.comp O.subtype} = n
section Moduli
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
def Transp {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O₁ O₂ : Type} [CommRing O₁] [CommRing O₂] {β₁ : O₁ →+* c.F}
    {β₂ : O₂ →+* c.F} (Z₁ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β₁) (Z₂ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β₂)
    {R : Type} [CommRing R] (y : Sp R ⟶ Xo.XF c) (v₁ : Sp (DualNumber R) ⟶ Z₁.t.G.left)
    (v₂ : Sp (DualNumber R) ⟶ Z₂.t.G.left) : Prop :=
  ∃ (w₁ : Sp (DualNumber R) ⟶ Z₁.oF.t.G.left) (w₂ : Sp (DualNumber R) ⟶ Z₂.oF.t.G.left),
    w₁ ≫ Z₁.oF.t.G.hom = spMap (algebraMap R (DualNumber R)) ≫ y ∧
    w₂ ≫ Z₂.oF.t.G.hom = spMap (algebraMap R (DualNumber R)) ≫ y ∧
    w₁ ≫ Z₁.m0.toSABMap.φ = w₂ ≫ Z₂.m0.toSABMap.φ ∧ w₁ ≫ Z₁.m.φ = v₁ ∧ w₂ ≫ Z₂.m.φ = v₂
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
def Link (Z : LocM.Mdl Y i₀) [IsDiscreteValuationRing (Z.i.c.V W)] (C : (nmodel Z).Comp) {O : Type} [CommRing O]
    {β : O →+* i₀.c.F} {T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β} {F : Type} [Field F] [NumberField F]
    {e : F ≃+* i₀.c.F} (Φ : FlagCpt T e) {b : 𝓞 F →+* Z.i.c.V W} (μ : Match Φ.Y b ((nmodel Z).comp C)) : Prop :=
  ∃ (a : Fin Z.m) (τ : (Y Z.i).X ⟶ (Y i₀).X) (mu : SABMap (Y Z.i).t (Y i₀).t τ)
    (y : μ.U.toScheme ⟶ (Xo i₀.l).XF i₀.c) (ψ : Γ(Z.X, (Z.U a).1) →+* ((nmodel Z).comp C).X.functionField)
    (f : i₀.c.F →+* ((nmodel Z).comp C).X.functionField)
    (g : EigFrame T f ((μ.U.fromSpecStalkOfMem _ μ.mem ≫ μ.h) ≫ Φ.π ≫ genι T)),
    μ.U ≤ (nmodel Z).compι C ⁻¹ᵁ (Z.U a).1 ∧ IsTrans i₀ Z.i τ mu ∧
    y ≫ (Y i₀).j = μ.U.ι ≫ (nmodel Z).compι C ≫ Z.π ≫ τ ∧ y ≫ T.jQ = μ.h ≫ Φ.π ∧
    spMap ψ ≫ Z.chart a = ((nmodel Z).comp C).X.fromSpecStalk (genericPoint _) ≫ (nmodel Z).compι C ∧
    (∀ σ i, Transp T (Y i₀) (μ.U.fromSpecStalkOfMem _ μ.mem ≫ y) (g.v σ i) ((Z.fr a).bc ψ σ i ≫ mu.φ)) ∧
    Φ.Carries (μ.U.fromSpecStalkOfMem _ μ.mem ≫ μ.h) g
end Moduli
end GlobalTheory.VertCmp
end


