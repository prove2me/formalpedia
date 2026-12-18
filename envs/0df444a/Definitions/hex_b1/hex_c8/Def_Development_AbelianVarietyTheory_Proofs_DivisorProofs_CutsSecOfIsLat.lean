-- Prove2me | Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:36:58.090487+00:00
-- url     : https://prove2.me/theorems/b1c8508b-6d41-5a6e-a856-11fb6e23afd1
-- title:
--   Cuts Sec Of Is Lat
-- statement:
--   Definitions and structural lemmas for Cuts Sec Of Is Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutsSecOfIsLat.lean

import Mathlib
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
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
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
namespace GlobalTheory.OmegaHT
section Forms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  (t : SAB H X) (p : ℕ)
def CutsHT {A : Type} [CommRing A] (x : Sp A ⟶ X) {g n : ℕ} (e : Fin g → (Sp (DualNumber A) ⟶ t.G.left))
    (η : Fin n → Fin g → A) : Prop :=
  ∀ (C : SCF p) (κ : A →+* ↥(intO ↥C.S)) (a : Fin g → ↥C.S) (v : Sp (DualNumber ↥C.S) ⟶ t.G.left),
    IsCombAtG t (spMap ((intO ↥C.S).subtype.comp κ) ≫ x)
      (fun i => spMap (dualMap ((intO ↥C.S).subtype.comp κ)) ≫ e i) a v →
      (v ∈ latHT t p (spMap ((intO ↥C.S).subtype.comp κ) ≫ x) ↔ ∀ j, ‖∑ i, (κ (η j i) : ↥C.S) * a i‖ ≤ 1)
def SpansP {A : Type} [CommRing A] {g n : ℕ} (η : Fin n → Fin g → A) : Prop :=
  ∃ M : Fin g → Fin n → A, ∀ i k, ∑ j, M i j * η j k = if i = k then (p : A) else 0
def LocGen {S : Scheme.{0}} (ρ : S ⟶ X) : Prop :=
  ∀ z : S, ∃ (V : S.affineOpens) (g n : ℕ) (e : Fin g → (Sp (DualNumber Γ(S, V.1)) ⟶ t.G.left))
    (η : Fin n → Fin g → Γ(S, V.1)), z ∈ V.1 ∧ IsTanBasis t (R := Γ(S, V.1)) (V.2.fromSpec ≫ ρ) e ∧ SpansP p η ∧
      CutsHT t p (A := Γ(S, V.1)) (V.2.fromSpec ≫ ρ) e η
def LocBasis {S : Scheme.{0}} (ρ : S ⟶ X) : Prop :=
  ∀ z : S, ∃ (V : S.affineOpens) (g : ℕ) (e : Fin g → (Sp (DualNumber Γ(S, V.1)) ⟶ t.G.left))
    (η : Fin g → Fin g → Γ(S, V.1)), z ∈ V.1 ∧ IsTanBasis t (R := Γ(S, V.1)) (V.2.fromSpec ≫ ρ) e ∧ SpansP p η ∧
      CutsHT t p (A := Γ(S, V.1)) (V.2.fromSpec ≫ ρ) e η
end Forms
def crd {X : Scheme.{0}} {F : X.Modules} {r : ℕ} {V V' : X.Opens} {s : Fin r → Γ(F, V')} (hs : GlobalTheory.VB.IsFrame s)
    (σ : Γ(F, V)) (i : Fin r) : Γ(X, V ⊓ V') :=
  (hs.basis inf_le_right).repr (resM F inf_le_left σ) i
def LocInSpan {X : Scheme.{0}} {F : X.Modules} {r : ℕ} {V V' : X.Opens} (η : Fin r → Γ(F, V)) (η' : Fin r → Γ(F, V')) :
    Prop :=
  ∀ z : X, z ∈ V → z ∈ V' → ∃ (U : X.Opens) (h : U ≤ V) (h' : U ≤ V'), z ∈ U ∧
    ∀ j, resM F h' (η' j) ∈ Submodule.span Γ(X, U) (Set.range fun l => resM F h (η l))
def SectionsSatisfyAtPrime (p : ℕ) {X : Scheme.{0}} {F : X.Modules} {r : ℕ} {V : X.Opens} (η : Fin r → Γ(F, V)) : Prop :=
  ∃ f : Fin r → Γ(F, V), GlobalTheory.VB.IsFrame f ∧ ∀ i, (p : Γ(X, V)) • f i ∈ Submodule.span Γ(X, V) (Set.range η)
section Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
def CutsSec (Z : LocM.Mdl Y i₀) {X : Scheme.{0}} (h : X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw) (b : Bool) {F : X.Modules}
    {s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)} (hs : ∀ a, GlobalTheory.VB.IsFrame (s a)) {V : X.Opens} {n : ℕ}
    (η : Fin n → Γ(F, V)) : Prop :=
  ∀ (y : Z.Pt) (w : Sp ↥(intO ↥y.C.S) ⟶ X), w ≫ h = y.z → ∀ (a : Fin Z.m) (φ : Γ(Z.X, (Z.U a).1) →+* ↥y.C.S),
    spMap φ ≫ Z.chart a = y.gen → ⊤ ≤ w ⁻¹ᵁ V →
      ∀ (cf : Fin r → ↥y.C.S) (v : Sp (DualNumber ↥y.C.S) ⟶ (Y Z.i).t.G.left),
        IsCombAtG (Y Z.i).t (y.gen ≫ Z.π) (fun i => (Z.fr a).bc φ (x i).1 (x i).2) cf v →
          (v ∈ lat (Y Z.i).t p (y.gen ≫ Z.π) b ↔
            ∀ j, ‖∑ i, cf i * valF (spMap (intO ↥y.C.S).subtype ≫ w) _ (crd (hs a) (η j) i)‖ ≤ 1)
def HasDualFrames (Z : LocM.Mdl Y i₀) {X : Scheme.{0}} (h : X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw) {F : X.Modules}
    {s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)} (hs : ∀ a, GlobalTheory.VB.IsFrame (s a)) : Prop :=
  ∀ (V : X.affineOpens) (g : ℕ) (e : Fin g → (Sp (DualNumber Γ(X, V.1)) ⟶ (Y Z.i).t.G.left)),
    IsTanBasis (Y Z.i).t (R := Γ(X, V.1)) (V.2.fromSpec ≫ h ≫ Z.π) e →
      ∃ f : Fin g → Γ(F, V.1), GlobalTheory.VB.IsFrame f ∧ ∀ (k : Type) [Field k] (κ : Γ(X, V.1) →+* k) (a : Fin Z.m)
        (φ : Γ(Z.X, (Z.U a).1) →+* k), spMap φ ≫ Z.chart a = spMap κ ≫ V.2.fromSpec ≫ h →
        ∀ (cf : Fin r → k) (v : Sp (DualNumber k) ⟶ (Y Z.i).t.G.left),
          IsCombAtG (Y Z.i).t (spMap κ ≫ V.2.fromSpec ≫ h ≫ Z.π) (fun i => (Z.fr a).bc φ (x i).1 (x i).2) cf v →
          IsCombAtG (Y Z.i).t (spMap κ ≫ V.2.fromSpec ≫ h ≫ Z.π) (fun l => spMap (dualMap κ) ≫ e l)
            (fun l => ∑ i, cf i * valF (spMap κ ≫ V.2.fromSpec) _ (crd (hs a) (f l) i)) v
def ToOpen (Z : LocM.Mdl Y i₀) {X : Scheme.{0}} (h : X ⟶ Z.X) : Prop :=
  ∀ η : X, (∀ y : X, y ⤳ η → y = η) → h η ∈ Z.opn
end Model
def RootSt : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (B : Vert.Model O),
    GlobalTheory.IsNormalScheme B.X → ∀ (p : ℕ) [Fact p.Prime] (a : ℕ), 0 < a →
    ∃ (B' : Vert.Model O) (f : Vert.Model.Hom B' B) (π : Γ(B'.X, ⊤)),
      GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ IsRootOfP p π a
def RingSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) [IsLocallyNoetherian X] (t : SAB H X),
    X.IsSeparated → ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
    [IsAlgClosed (FractionRing A)] (x : Sp A ⟶ X) (g : ℕ) (e : Fin g → (Sp (DualNumber A) ⟶ t.G.left)),
    IsTanBasis t x e → ∃ (n : ℕ) (η : Fin n → Fin g → A), SpansP p η ∧ CutsHT t p x e η
def GenSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) [IsLocallyNoetherian X] (t : SAB H X),
    X.IsSeparated → ∀ (p : ℕ) [Fact p.Prime], ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (B : Vert.Model O),
    GlobalTheory.IsNormalScheme B.X → ∀ ρ : B.X ⟶ X,
    ∃ (B' : Vert.Model O) (f : Vert.Model.Hom B' B), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ LocGen t p (f.f ≫ ρ)
def BasisSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) (t : SAB H X) (p : ℕ) [Fact p.Prime],
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (B : Vert.Model O),
    GlobalTheory.IsNormalScheme B.X → ∀ ρ : B.X ⟶ X, LocGen t p ρ →
    ∃ (B' : Vert.Model O) (f : Vert.Model.Hom B' B), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ LocBasis t p (f.f ≫ ρ)
def LinkSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p)
    (Z : LocM.Mdl Y i₀) (X : Scheme.{0}) (h : X ⟶ Z.X) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x →
    ∃ (F : X.Modules) (s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)) (k : IsLat Z h x true false F s),
      GlobalTheory.VB.IsVB F r ∧ HasDualFrames Z h x k.frame
def SpanSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p)
    (Z : LocM.Mdl Y i₀), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ [IsDiscreteValuationRing (Z.i.c.V W)]
    (B : Vert.Model (Z.i.c.V W)), GlobalTheory.IsNormalScheme B.X → ∀ h : B.X ⟶ Z.X, ToOpen Z h →
    ∀ (r : ℕ) (x : Fin r → Letter Dw), ∀ (b : Bool) (F : B.X.Modules)
    (s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)) (hs : ∀ a, GlobalTheory.VB.IsFrame (s a)) (V V' : B.X.Opens)
    (η : Fin r → Γ(F, V)) (η' : Fin r → Γ(F, V')), SectionsSatisfyAtPrime p η → SectionsSatisfyAtPrime p η' → CutsSec Z h x b hs η →
    CutsSec Z h x b hs η' → LocInSpan η η'
def GlueSt : Prop :=
  ∀ (X : Scheme.{0}) (F : X.Modules) (r : ℕ) (J : Type) (V : J → X.Opens) (η : ∀ α, Fin r → Γ(F, V α)),
    (∀ z : X, ∃ α, z ∈ V α) →
    (∀ α (U : X.Opens) (h : U ≤ V α), LinearIndependent Γ(X, U) fun l => resM F h (η α l)) →
    (∀ α β, LocInSpan (η α) (η β)) →
    ∃ (G : X.Modules) (ι : G ⟶ F), GlobalTheory.VB.IsVB G r ∧
      ∀ α, ∃ e : Fin r → Γ(G, V α), GlobalTheory.VB.IsFrame e ∧ ∀ l, ι.app _ (e l) = η α l
def BundleSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p)
    (Z : LocM.Mdl Y i₀), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ [IsDiscreteValuationRing (Z.i.c.V W)]
    (B : Vert.Model (Z.i.c.V W)), GlobalTheory.IsNormalScheme B.X → ∀ h : B.X ⟶ Z.X, ToOpen Z h →
    ∀ (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x → LocBasis (Y Z.i).t p (h ≫ Z.π) →
    ∃ (F : B.X.Modules) (s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)), GlobalTheory.VB.IsVB F r ∧ IsLat Z h x true true F s
def MapSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p)
    (Z : LocM.Mdl Y i₀), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ [IsDiscreteValuationRing (Z.i.c.V W)]
    (B : Vert.Model (Z.i.c.V W)), GlobalTheory.IsNormalScheme B.X → ∀ h : B.X ⟶ Z.X, ToOpen Z h →
    ∀ (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x → ∀ (b b' : Bool) (F F' : B.X.Modules)
    (s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)) (s' : ∀ a : Fin Z.m, Fin r → Γ(F', h ⁻¹ᵁ (Z.U a).1)),
    GlobalTheory.VB.IsVB F r → GlobalTheory.VB.IsVB F' r → IsLat Z h x true b F s → IsLat Z h x true b' F' s' →
    ∀ (g : Γ(B.X, ⊤)) (c : 𝓞 E),
    (∀ (y : Z.Pt) (w : Sp ↥(intO ↥y.C.S) ⟶ B.X), w ≫ h = y.z → ∀ v : Sp (DualNumber ↥y.C.S) ⟶ (Y Z.i).t.G.left,
      IsTanAtG (Y Z.i).t (y.gen ≫ Z.π) v → v ∈ lat (Y Z.i).t p (y.gen ≫ Z.π) b' →
        spMap (epsMul (valF (spMap (intO ↥y.C.S).subtype ≫ w) ⊤ g)) ≫ v ≫ ((Y Z.i).t.act.act c).left ∈
          lat (Y Z.i).t p (y.gen ≫ Z.π) b) →
    ∃ φ : F ⟶ F', ∀ (a : Fin Z.m) (i : Fin r), φ.app _ (s a i) =
      (resG B.X le_top g * (h.app (Z.U a).1).hom (Z.alg a (embK Z.i.c (x i).1 c))) • s' a i
def ExtSt : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X] (F G : X.Modules) (r m : ℕ) (A : X.Opens) (s : Fin r → Γ(F, A)) (φ ψ : F ⟶ G),
    genericPoint X ∈ A → GlobalTheory.VB.IsFrame s → GlobalTheory.VB.IsVB G m → (∀ i, φ.app A (s i) = ψ.app A (s i)) → φ = ψ
end GlobalTheory.OmegaHT


