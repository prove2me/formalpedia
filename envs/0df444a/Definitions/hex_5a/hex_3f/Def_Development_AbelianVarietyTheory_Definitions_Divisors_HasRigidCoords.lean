-- Prove2me | Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:49:42.408985+00:00
-- url     : https://prove2.me/theorems/5a3f7a8c-ab86-5b46-9c03-4b0fcefae90b
-- title:
--   Has Rigid Coords
-- statement:
--   Definitions and structural lemmas for Has Rigid Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasRigidCoords.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_6f.hex_1b.Thm_Formalism_L2_Host_TupTied_psi_gen
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_3f.hex_86.Thm_GlobalTheory_CoordToExt_c_add
import Theorems.hex_b8.hex_4b.Thm_GlobalTheory_CubeLift_Reduces_even
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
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
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_43.hex_50.Thm_GlobalTheory_MatchTerm_Cl_tor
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
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_TraitOrder_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon
def mulDeg {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (n : ℕ) : DegPre R :=
  { D with
    c := fun y => D.c (n • y)
    c_add := fun a b => by rw [nsmul_add, D.c_add]
    psi := fun y => D.psi (n • y)
    psi_gen := fun y => D.psi_gen (n • y) }
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def lowMap {l : Geo.Tor.Level H} (c : Coeff l) {A : Type} [CommRing A] (b : c.F →+* A) : Sp A ⟶ Sp (KA (LowDat.lowLevel l)) :=
  spMap (b.comp (IntermediateField.inclusion (LowDat.ka_le l c)).toRingHom)
abbrev LowObj (D' : Datum H) {l : Geo.Tor.Level H} (c : Coeff l) {A : Type} [CommRing A] (b : c.F →+* A) :=
  Obj D' (LowDat.lowLevel l) (baseKA (LowDat.lowLevel l)) (lowMap c b)
def IsAbPart {A : Type} [CommRing A] [IsDomain A] (t : SAB H (Sp A)) (Q : DegPre A) [Module (𝓞 E) Q.X]
    (oQ : letI := H.starRing; Q.OAct (𝓞 E)) (φB : t.G.left ⟶ Q.P.A.left) : Prop :=
  IsGrpPullback t.G Q.P.A (𝟙 _) φB ∧
    (letI := H.starRing; ∀ x : 𝓞 E, (t.act.act x).left ≫ φB = φB ≫ (oQ.onB.act x).left) ∧
    ∃ w : LB.Iso t.PP.L (Q.P.L.pull φB), w.IsGen
structure LowBase (D' : Datum H) {l : Geo.Tor.Level H} (c : Coeff l) where

  W : Type
  [ring : CommRing W]
  [dom : IsDomain W]
  [reg : IsRegularLocalRing W]

  b : c.F →+* W
  ft : b.EssFiniteType

  o : LowObj D' c b

  D : DegPre W
  [mod : Module (𝓞 E) D.X]

  oa : letI := H.starRing; D.OAct (𝓞 E)
  even : D.PsiEven
  bimult : D.TauBimult
  gen : ∀ y, PsiUnitOn D y Set.univ
  w0 : letI := H.starRing; TraceFormTwistIso D oa H.w0

  φB : o.t.G.left ⟶ D.P.A.left
  ab : IsAbPart o.t D oa φB
  fineRed : ∀ (A : Type) [CommRing A] [IsReduced A] (f₁ f₂ : W →+* A), f₁.comp b = f₂.comp b →
    ∀ (o' : LowObj D' c (f₁.comp b)) (m₁ : ObjMap o' o (spMap f₁)) (m₂ : ObjMap o' o (spMap f₂))
      (x : D.X → (Sp A ⟶ o'.t.G.left)), (∀ y, x y ≫ m₁.toSABMap.φ ≫ φB = spMap f₁ ≫ (D.c y).left) →
      (∀ y, x y ≫ m₂.toSABMap.φ ≫ φB = spMap f₂ ≫ (D.c y).left) → (∀ y, x y ≫ o'.t.G.hom = 𝟙 _) → f₁ = f₂
  fineEps : ∀ (k : Type) [Field k] (f : W →+* DualNumber k) (o' : LowObj D' c (f.comp b)) (m₁ : ObjMap o' o (spMap f))
      (m₂ : ObjMap o' o (spMap (GlobalTheory.RigChart.constHom f))) (x : D.X → (Sp (DualNumber k) ⟶ o'.t.G.left)),
      (∀ y, x y ≫ m₁.toSABMap.φ ≫ φB = spMap f ≫ (D.c y).left) →
      (∀ y, x y ≫ m₂.toSABMap.φ ≫ φB = spMap (GlobalTheory.RigChart.constHom f) ≫ (D.c y).left) →
      (∀ y, x y ≫ o'.t.G.hom = 𝟙 _) → f = GlobalTheory.RigChart.constHom f
  dim : letI := ((residue W).comp b).toAlgebra
    ∃ a t : ℕ, ringKrullDim W = a ∧ Algebra.trdeg c.F (ResidueField W) = t ∧
      a + t = D'.dim + Module.finrank (𝓞 E) D.X * (Module.finrank ℚ E / 2 * (D'.p + D'.q))
attribute [instance] LowBase.ring LowBase.dom LowBase.reg LowBase.mod
def DivFrom {D' : Datum H} {l : Geo.Tor.Level H} {c : Coeff l} (L : LowBase D' c) {V : Type} [CommRing V] [IsDomain V]
    (Q : DegPre V) [Module (𝓞 E) Q.X] (oQ : letI := H.starRing; Q.OAct (𝓞 E)) (iw : L.W →+* V) {I : Type} [Fintype I]
    (s : I → V) (ε : I → LinearMap.BilinForm ℤ L.D.X) (e : Q.X ≃ₗ[𝓞 E] L.D.X) : Prop :=
  ∃ (g : Q.X → (FractionRing V)ˣ) (hD : IsPullDeg iw (mulDeg L.D l.M') (GlobalTheory.PolDeg.rescale Q g)),
    (∀ y, (((g y)⁻¹ : (FractionRing V)ˣ) : FractionRing V) =
      ∏ k, algebraMap V (FractionRing V) (s k) ^ ((l.M' : ℤ) * ε k (e y) (H.w0 • e y))) ∧
    (∀ y : Q.X, hD.xe y = e y) ∧
    (letI := H.starRing; ∀ x : 𝓞 E, (oQ.onB.act x).left ≫ hD.e.hom.left ≫ pullback.fst L.D.P.A.hom (specOf iw) =
      hD.e.hom.left ≫ pullback.fst L.D.P.A.hom (specOf iw) ≫ (L.oa.onB.act x).left)
variable {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {φ : InvFun (𝓞 E)}
  {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
structure Canon (C : MonoFam Xo c φ R) where

  D' : Datum H
  hp : D'.p + Module.finrank (𝓞 E) C.P.D.toPre.X = Dw.p
  hq : D'.q + Module.finrank (𝓞 E) C.P.D.toPre.X = Dw.q

  L : LowBase D' c

  N : ℕ

  ε : Module.Basis (Fin C.m ⊕ Fin N) ℤ (balForms H.bar L.D.X)

  e : C.P.D.toPre.X ≃ₗ[𝓞 E] L.D.X
  cone : ∀ i, C.δ i = pull e.toLinearMap (ε (.inl i) : LinearMap.BilinForm ℤ L.D.X)

  ψ : MvPolynomial (Fin C.m ⊕ Fin N) L.W →+* R
  compl : GlobalTheory.TChart.IsComplAt ψ
  ψ_loc : IsLocalHom (ψ.comp MvPolynomial.C)
  base : (ψ.comp MvPolynomial.C).comp L.b = C.b
  bd : ∀ i, ψ (MvPolynomial.X (.inl i)) = C.s i
  tor : ∀ k, IsUnit (ψ (MvPolynomial.X (.inr k)))
  data : DivFrom L C.P.D.toPre C.P.oD (ψ.comp MvPolynomial.C) (fun k => ψ (MvPolynomial.X k))
    (fun k => (ε k : LinearMap.BilinForm ℤ L.D.X)) e
def PointRigidB (C : MonoFam Xo c φ R) (τ₀ : Gens C.P.D.toPre) {N : ℕ} (s : Fin C.m ⊕ Fin N → R) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ev : R →+* K) (k₀ : Subfield K), IsAlgClosed k₀ →
    Nonempty (k₀ →+* AlgebraicClosure (ResidueField R)) → SepAtB C.P.D.toPre τ₀ s ev k₀ →
    (∀ r ∈ maximalIdeal R, ev r = 0) ∧ ∀ r, ev r ∈ k₀
def HasRigidCoords (C : MonoFam Xo c φ R) : Prop :=
  ∃ (N : ℕ) (s : Fin C.m ⊕ Fin N → R) (ε : Module.Basis (Fin C.m ⊕ Fin N) ℤ (balForms H.bar C.P.D.toPre.X))
    (τ₀ : Gens C.P.D.toPre), (∀ i, s (.inl i) = C.s i) ∧ (∀ i, (ε (.inl i) : LinearMap.BilinForm ℤ _) = C.δ i) ∧
    (∀ k, IsUnit (s (.inr k))) ∧
    TauIn C.P.D.toPre τ₀ (fun k => s (finSumFinEquiv.symm k))
      (fun k => (l.M' : ℤ) • (ε (finSumFinEquiv.symm k) : LinearMap.BilinForm ℤ C.P.D.toPre.X)) ∧
    PointRigidB C τ₀ s
def IsTautB {k : Type} [Field k] {m e : ℕ} (C : MonoFam Xo c φ (ChartRing k m e)) : Prop :=
  IsTaut C ∧ HasRigidCoords C
def Through {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (C : MonoFam Xo c φ V) (C₁ : MonoFam Xo c φ R)
    (θ : R →+* V) : Prop :=
  ∃ (yo : Sp (Localization.Away (∏ i, C₁.s i)) ⟶ Xo.XF c)
    (κ : Sp (FractionRing V) ⟶ Sp (Localization.Away (∏ i, C₁.s i))),
    (∀ g : Sp (FractionRing R) ⟶ Sp (Localization.Away (∏ i, C₁.s i)),
      g ≫ spMap (algebraMap R (Localization.Away (∏ i, C₁.s i))) = jK R → g ≫ yo = C₁.y) ∧
    κ ≫ spMap (algebraMap R (Localization.Away (∏ i, C₁.s i))) = jK V ≫ spMap θ ∧ κ ≫ yo = C.y
end GlobalTheory.UCanon


