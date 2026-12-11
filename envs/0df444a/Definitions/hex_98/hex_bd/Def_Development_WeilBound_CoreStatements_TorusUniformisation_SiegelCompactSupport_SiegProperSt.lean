-- Prove2me | Definitions.hex_98.hex_bd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_SiegProperSt
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_SiegProperSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:40:17.894543+00:00
-- url     : https://prove2.me/theorems/98bdb4fd-51f4-5fb1-8ea7-08fbc0994049
-- title:
--   Sieg Proper St
-- statement:
--   Definitions and structural lemmas for Sieg Proper St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/SiegelCompactSupport/SiegProperSt.lean

import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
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
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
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
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory.LN
open scoped CategoryTheory.Obj
namespace PositivityTheory.Member.SiegelModularCharts
def SiegPt {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X Y : Scheme.{0}} (t : SAB H X)
    {g n : ℕ} {B : Type} [CommRing B] {ζ : B} {s : Y ⟶ Sp B} (u : SiegPre g n ζ s) (y : X ⟶ Y)
    (α : t.G.left ⟶ u.A.left) : Prop :=
  IsGrpPullback t.G u.A y α ∧ ∃ α₂ : (G2 t.G).left ⟶ (G2 u.A).left, IsSquare α α₂ ∧ LBIso (abelian₂ t.G t.PP.L) (u.P.pull α₂)
def GenLam {Y S : Scheme.{0}} {g n : ℕ} {B : Type} [CommRing B] {ζ : B} {s : Y ⟶ Sp B} (u : SiegPre g n ζ s) {G : Over S}
    (e : u.A.left ⟶ G.left) {R : Type} [CommRing R] [IsDomain R] (G₁ : Over (Sp R)) [GrpObj G₁] [IsCommMonObj G₁]
    (φ₁ : G₁.left ⟶ G.left) (L : LB G₁.left) : Prop :=
  ∃ α₂ : pullback (G2 G₁).hom (jK R) ⟶ (G2 u.A).left,
    α₂ ≫ (fst u.A u.A).left ≫ e = pullback.fst _ _ ≫ (fst G₁ G₁).left ≫ φ₁ ∧
    α₂ ≫ (snd u.A u.A).left ≫ e = pullback.fst _ _ ≫ (snd G₁ G₁).left ≫ φ₁ ∧
    LBIso ((abelian₂ G₁ L).pull (pullback.fst (G2 G₁).hom (jK R))) (u.P.pull α₂)
def SiegObjSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B F B' : Type) [CommRing B]
    [Field F] [CommRing B'] (b : Base l B) (X : Scheme.{0}) (s : X ⟶ Sp B) (sF : X ⟶ Sp F) (o : Obj D l b s) (z : F) (n : ℕ)
    (ζ : B') (κ : B' →+* F), 1 ≤ D.p + D.q → IsReduced X → IsLocallyNoetherian X → IsPrimitiveRoot z l.M → n ∣ l.M →
    κ ζ = z ^ (l.M / n) →
    ∃ (u : SiegPre (Module.finrank ℚ E / 2 * (D.p + D.q)) n ζ (sF ≫ spMap κ)) (α : o.t.G.left ⟶ u.A.left),
      u.Principal ∧ SiegPt o.t u (𝟙 X) α
def SiegProperSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l)
    (oF : Obj D l (baseKA l) (pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s))
    (_ : ObjMap oF Xo.univ (pullback.fst _ _)) (g n : ℕ) (B : Type) [CommRing B] (ζ : B) (F : SFam g n ζ) (κ : B →+* c.F)
    (y : Xo.XF c ⟶ F.X) (hy : y ≫ F.s = pullback.snd _ _ ≫ spMap κ) (α : oF.t.G.left ⟶ F.univ.A.left),
    1 ≤ D.p + D.q → SiegPt oF.t F.univ y α → IsProper (pullback.lift y (pullback.snd _ _) hy)
def SiegQFinSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l)
    (oF : Obj D l (baseKA l) (pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s))
    (_ : ObjMap oF Xo.univ (pullback.fst _ _)) (g n : ℕ) (B : Type) [CommRing B] (ζ : B) (F : SFam g n ζ) (κ : B →+* c.F)
    (y : Xo.XF c ⟶ F.X) (hy : y ≫ F.s = pullback.snd _ _ ≫ spMap κ) (α : oF.t.G.left ⟶ F.univ.A.left),
    1 ≤ D.p + D.q → SiegPt oF.t F.univ y α → LocallyQuasiFinite (pullback.lift y (pullback.snd _ _) hy)
def LBExtSt : Prop :=
  ∀ (n : ℕ), n ≠ 0 → ∀ (X Y : Scheme.{0}) (s : X ⟶ Sp (cycAway n)) (j : Y ⟶ X), Smooth s → QuasiCompact s →
    IsOpenImmersion j → ∀ L : LB Y, L.IsLB → ∃ L' : LB X, L'.IsLB ∧ LBIso L (L'.pull j)
def TripleExtSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X U : Scheme.{0}) (j : U ⟶ X) (z : X ⟶ Sp ℤ),
    Geo.Tor.IsNormalScheme X → LocallyOfFiniteType z → Flat z → QuasiCompact z → IsPreimmersion j → Flat j → IsDominant j →
    QuasiCompact j → IsLocallyNoetherian U → ∀ (G : Over X) [GrpObj G], IsSemiAbelian G →
    ∀ (t₀ : SAB H U) (a : t₀.G.left ⟶ G.left) (a₂ : (G2 t₀.G).left ⟶ (G2 G).left) (P : LB (G2 G).left),
      IsProper t₀.G.hom → IsGrpPullback t₀.G G j a → IsSquare a a₂ → P.IsLB → LBIso (abelian₂ t₀.G t₀.PP.L) (P.pull a₂) →
      ∃ (t : SAB H X) (ψ : t.G.left ⟶ G.left) (m : SABMap t₀ t j), IsGrpPullback t.G G (𝟙 X) ψ ∧ m.φ ≫ ψ = a
def SepSplitSt : Prop :=
  ∀ (k : Type) [Field k] (G : Over (Sp k)) [GrpObj G], IsSemiAbelian G →
    ∃ (k' : Type) (_ : Field k') (_ : Algebra k k'), FiniteDimensional k k' ∧ Algebra.IsSeparable k k' ∧
      Nonempty (TorusExtension ((Over.pullback (spMap (algebraMap k k'))).obj G))
def ThetaLocSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    (t : SAB H (Sp R)), IsCN R → PolAt t (jK R) → SplitOver t.G (maximalIdeal R) → ThetaNZ t.G t.PP.L
def ThetaDescSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Scheme.{0}) [IsLocallyNoetherian X] (t : SAB H X)
    (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (ξ : Sp R ⟶ X) (t' : SAB H (Sp R)) (_ : SABMap t' t ξ),
    Geo.Tor.IsNormalScheme X → IsCN R → (Scheme.stalkClosedPointTo ξ).hom.Flat → PolAt t' (jK R) → ThetaNZ t'.G t'.PP.L →
    ∃ V : X.Opens, ξ (closedPoint R) ∈ V ∧ ∃ θ ∈ secOn t.PP.L (t.G.hom ⁻¹ᵁ V),
      ∀ y ∈ V, ∃ (g : t.G.left) (i : t.PP.L.ι), t.G.hom g = y ∧ g ∈ t.G.left.basicOpen (θ i)
def PeriodCmpSt : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], IsCN R →
    ∀ (D D' : DegData R (maximalIdeal R)) (A A' : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G],
    IsSemiAbelian G → ∀ (U : Unif (maximalIdeal R) D A G) (U' : Unif (maximalIdeal R) D' A' G),
    LBIso ((abelian₂ G U.LG.L).pull (pullback.fst (G2 G).hom (jK R))) ((abelian₂ G U'.LG.L).pull (pullback.fst (G2 G).hom (jK R))) →
    ∃ ε : D.toPre.X ≃+ D'.toPre.X, ∀ y r r', PsiCoord D.toPre y r → PsiCoord D'.toPre (ε y) r' → Associated r r'
def ChartCmpSt : Prop :=
  ∀ (g n : ℕ) (B : Type) [CommRing B] (ζ : B) (F : SFam g n ζ) (S : Scheme.{0}) (j : F.X ⟶ S) (G : Over S) [GrpObj G]
    (e : F.univ.A.left ⟶ G.left), IsOpenImmersion j → IsSemiAbelian G → IsGrpPullback F.univ.A G j e →
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (ξ : Sp R ⟶ S) (m : ℕ) (t : Fin m → R)
      (R' : Type) [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R') (r : Fin m → R')
      (G' : Over (Sp R')) [GrpObj G'] [IsCommMonObj G'] (π : G'.left ⟶ G.left) (D : DegData R' (maximalIdeal R'))
      (A : PolAV (Sp (FractionRing R'))) (U : Unif (maximalIdeal R') D A G') (γ : Fin m → LinearMap.BilinForm ℤ D.toPre.X),
      IsCN R → IsCN R' → (∀ p : Sp R, ξ p ∈ Set.range j ↔ ∏ i, t i ∉ p.asIdeal) → Function.Injective ρ → ρ.Finite →
      IsLocalHom ρ → (∀ i, r i ^ 2 = ρ (t i)) → IsUnifOf F j e (spMap ρ ≫ ξ) π U →
      (IsMonomial D.toPre r fun i => (2 * n : ℤ) • γ i) →
    ∀ (R₁ : Type) [CommRing R₁] [IsDomain R₁] [IsLocalRing R₁] (f : R →+* R₁) (G₁ : Over (Sp R₁)) [GrpObj G₁]
      [IsCommMonObj G₁] (φ₁ : G₁.left ⟶ G.left) (D₁ : DegData R₁ (maximalIdeal R₁)) (A₁ : PolAV (Sp (FractionRing R₁)))
      (U₁ : Unif (maximalIdeal R₁) D₁ A₁ G₁), IsCN R₁ → IsLocalHom f → IsGrpPullback G₁ G (spMap f ≫ ξ) φ₁ →
      Set.range (jK R₁ ≫ spMap f ≫ ξ) ⊆ Set.range j → GenLam F.univ e G₁ φ₁ U₁.LG.L →
      ∃ ε : D₁.toPre.X ≃+ D.toPre.X, ∀ y r₁, PsiCoord D₁.toPre y r₁ →
        ∃ k : Fin m → ℕ, (∀ i, (k i : ℤ) = n * γ i (ε y) (ε y)) ∧ Associated (r₁ ^ 2) (∏ i, f (t i) ^ k i)
def EtCplSt : Prop :=
  ∀ (X S : Scheme.{0}) [IsLocallyNoetherian S] (π : X ⟶ S) (w : X ⟶ Sp ℤ) (z : X), Geo.Tor.IsNormalScheme X →
    LocallyOfFiniteType w → Flat w → ∀ (R : Type) [CommRing R] [IsLocalRing R] (ξ : Sp R ⟶ S), IsNoetherianRing R →
    IsAdicComplete (maximalIdeal R) R → ξ (closedPoint R) = π z → IsEtaleCompletion (Scheme.stalkClosedPointTo ξ).hom →
    ((residue R).comp (Scheme.stalkClosedPointTo ξ).hom).FormallyUnramified →
    ∀ (k : Type) [Field k] [Algebra (X.residueField z) k], FiniteDimensional (X.residueField z) k →
      Algebra.IsSeparable (X.residueField z) k →
    ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : IsLocalRing R₁) (ξ₁ : Sp R₁ ⟶ X) (f : R →+* R₁)
      (ι : k →+* R₁ ⧸ maximalIdeal R₁), IsCN R₁ ∧ ξ₁ (closedPoint R₁) = z ∧
      IsEtaleCompletion (Scheme.stalkClosedPointTo ξ₁).hom ∧
      ((residue R₁).comp (Scheme.stalkClosedPointTo ξ₁).hom).FormallyUnramified ∧ IsLocalHom f ∧
      ξ₁ ≫ π = spMap f ≫ ξ ∧
      spMap (Ideal.Quotient.mk (maximalIdeal R₁)) ≫ ξ₁ =
        spMap ι ≫ Spec.map (CommRingCat.ofHom (algebraMap (X.residueField z) k)) ≫ X.fromSpecResidueField z
def HodgeSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l)
    (O : Type) [CommRing O] (β : O →+* c.F) (C : Model Xo c β) (S : Scheme.{0}) (G : Over S) [GrpObj G] (g : ℕ)
    (π : C.X ⟶ S) (φ : C.t.G.left ⟶ G.left), IsSemiAbelian G → SmoothOfRelativeDimension g G.hom →
    IsGrpPullback C.t.G G π φ → (GlobalTheory.FlagMod.detOm C).IsLB → LBIso (GlobalTheory.FlagMod.detOm C) ((hodge G g).pull π)
def SiegOver {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
    {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (C : Model Xo c β) {g n : ℕ} {B : Type} [CommRing B] {ζ : B}
    (F : SFam g n ζ) {S : Scheme.{0}} (j : F.X ⟶ S) {G : Over S} [GrpObj G] (e : F.univ.A.left ⟶ G.left) (π : C.X ⟶ S)
    (φ : C.t.G.left ⟶ G.left) : Prop :=
  IsAffineHom π ∧ IsGrpPullback C.t.G G π φ ∧
    ∃ (y : Xo.XF c ⟶ F.X) (α : C.oF.t.G.left ⟶ F.univ.A.left), y ≫ j = C.j ≫ π ∧ α ≫ e = C.m.φ ≫ φ ∧
      SiegPt C.oF.t F.univ y α
end PositivityTheory.Member.SiegelModularCharts


