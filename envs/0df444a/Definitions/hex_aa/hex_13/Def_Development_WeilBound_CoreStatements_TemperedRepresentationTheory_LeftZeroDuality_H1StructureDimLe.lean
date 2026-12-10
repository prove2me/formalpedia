-- Prove2me | Definitions.hex_aa.hex_13.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_LeftZeroDuality_H1StructureDimLe
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_LeftZeroDuality_H1StructureDimLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:10:01.030661+00:00
-- url     : https://prove2.me/theorems/aa130698-d61d-533c-9f29-8a0ab463c898
-- title:
--   H1 Structure Dim Le
-- statement:
--   Definitions and structural lemmas for H1 Structure Dim Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/LeftZeroDuality/H1StructureDimLe.lean

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.ObstructionTrivialLocus
def H1StructureDimLe : Prop :=
  ∀ (k : Type) [Field k] (A : Over (Sp k)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
    Module.Finite k (GlobalTheory.CechDR.HO1 A.hom) ∧ Module.finrank k (GlobalTheory.CechDR.HO1 A.hom) ≤ g
def IsTrivLocus {S : Scheme.{0}} (A : Over S) {Y Z : Over S} (N : LB (A ⊗ Y).left) (i : Z ⟶ Y) : Prop :=
  IsClosedImmersion i.left ∧
    ∀ (T : Over S) (y : T ⟶ Y), Triv (ev N (fst A T) (snd A T ≫ y)) ↔ ∃ z : T ⟶ Z, z ≫ i = y
def TrivLocus : Prop :=
  ∀ (S : Scheme.{0}) (A Y : Over S) [GrpObj A], IsAbelianScheme A → IsLocallyNoetherian Y.left →
    ∀ N : LB (A ⊗ Y).left, N.IsLB → Triv (ev N (1 : Y ⟶ A) (𝟙 Y)) → ∃ (Z : Over S) (i : Z ⟶ Y), IsTrivLocus A N i
def FewEquations : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ),
    IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ M : LB A.left, M.IsLB → ∀ I : Ideal R, I ≠ ⊤ →
    (∀ J : Ideal R, Triv (M.pull (pullback.fst A.hom (spMap (Ideal.Quotient.mk J)))) ↔ I ≤ J) →
    ∃ f : Fin g → R, Ideal.span (Set.range f) = I
def CIFlat : Prop :=
  ∀ (R C : Type) [CommRing R] [IsNoetherianRing R] [CommRing C] [Algebra R C] (g : ℕ),
    Algebra.IsStandardSmoothOfRelativeDimension g R C → ∀ f : Fin g → C,
    Algebra.QuasiFinite R (C ⧸ Ideal.span (Set.range f)) → Module.Flat R (C ⧸ Ideal.span (Set.range f))
def TrivLocusFlat : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (A Y Z : Over S) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g Y.hom →
    ∀ N : LB (A ⊗ Y).left, N.IsLB → ∀ i : Z ⟶ Y, IsTrivLocus A N i → LocallyQuasiFinite Z.hom → Flat Z.hom
def LeftFinite {S : Scheme.{0}} (A B : Over S) (P : LB (A ⊗ B).left) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ S),
    Set.Finite {x : Over.mk t ⟶ A | Triv (ev P (fst (Over.mk t) B ≫ x) (snd (Over.mk t) B))}
def LeftZero {S : Scheme.{0}} (A B : Over S) [GrpObj A] (P : LB (A ⊗ B).left) : Prop :=
  ∀ (T : Over S) (x : T ⟶ A), Triv (ev P (fst T B ≫ x) (snd T B)) → x = 1
def RightZero {S : Scheme.{0}} (A B : Over S) [GrpObj B] (P : LB (A ⊗ B).left) : Prop :=
  ∀ (T : Over S) (y : T ⟶ B), Triv (ev P (fst A T) (snd A T ≫ y)) → y = 1
structure PreDual {S : Scheme.{0}} (A B : Over S) [GrpObj A] [GrpObj B] (P : LB (A ⊗ B).left) : Prop where
  isLB : P.IsLB
  add₁ : IsAdditive P
  add₂ : IsAdditive (swap P)
  right : RightZero A B P
  left : LeftFinite A B P
def PointSurj : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (A B : Over (Sp k)) [GrpObj A] [GrpObj B], IsAbelianScheme A →
    IsAbelianScheme B → ∀ P : LB (A ⊗ B).left, P.IsLB → IsAdditive P → IsAdditive (swap P) →
    Set.Finite {x : 𝟙_ (Over (Sp k)) ⟶ A | Triv (ev P (toUnit B ≫ x) (𝟙 B))} →
    ∀ M : LB (A ⊗ 𝟙_ (Over (Sp k))).left, M.IsLB → IsAdditive M →
    ∃ y : 𝟙_ (Over (Sp k)) ⟶ B, LBIso M (ev P (fst A _) (snd A _ ≫ y))
def UnivNoeth {S : Scheme.{0}} (A B : Over S) [GrpObj A] (P : LB (A ⊗ B).left) : Prop :=
  ∀ (C : Type) [CommRing C] [IsNoetherianRing C] (t : Sp C ⟶ S) (M : LB (A ⊗ Over.mk t).left), M.IsLB →
    IsAdditive M → ∃ x : Over.mk t ⟶ B, LBIso M (ev P (fst A _) (snd A _ ≫ x))
def FinDual : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A B : Over (Sp R)) [GrpObj A] [GrpObj B] (g : ℕ),
    IsAbelianScheme A → IsAbelianScheme B → SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g B.hom →
    ∀ P : LB (A ⊗ B).left, PreDual A B P → IsDual A B P
def KFinite : Prop :=
  ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A], IsAbelianScheme A → ∀ L : LB A.left, L.IsLB → Out.RelAmple A L →
    LeftFinite A A (abelian₂ A L)
def H90 : Prop :=
  ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), Flat f → LocallyOfFinitePresentation f → Surjective f →
    ∀ u : Γ(pullback f f, ⊤), IsUnit u →
    (∀ (W : Scheme.{0}) (a b c : W ⟶ X) (hab : a ≫ f = b ≫ f) (hbc : b ≫ f = c ≫ f),
      (pullback.lift a c (hab.trans hbc)).appTop u =
        (pullback.lift a b hab).appTop u * (pullback.lift b c hbc).appTop u) →
    ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∃ t : Γ((f ⁻¹ᵁ U).toScheme, ⊤), IsUnit t ∧
      ∀ (W : Scheme.{0}) (a b : W ⟶ (f ⁻¹ᵁ U).toScheme) (hab : (a ≫ (f ⁻¹ᵁ U).ι) ≫ f = (b ≫ (f ⁻¹ᵁ U).ι) ≫ f),
        a.appTop t = (pullback.lift (a ≫ (f ⁻¹ᵁ U).ι) (b ≫ (f ⁻¹ᵁ U).ι) hab).appTop u * b.appTop t
def RigDescent : Prop :=
  ∀ (S : Scheme.{0}) (A X Y : Over S) [GrpObj A], IsAbelianScheme A → ∀ q : X ⟶ Y, Flat q.left →
    LocallyOfFinitePresentation q.left → Surjective q.left →
    (∀ N : LB (A ⊗ Y).left, N.IsLB → Triv (ev N (1 : Y ⟶ A) (𝟙 Y)) → Triv (ev N (fst A X) (snd A X ≫ q)) → Triv N) ∧
    ∀ M : LB (A ⊗ X).left, M.IsLB → Triv (ev M (1 : X ⟶ A) (𝟙 X)) →
      (∀ (T : Over S) (x x' : T ⟶ X), x ≫ q = x' ≫ q →
        LBIso (ev M (fst A T) (snd A T ≫ x)) (ev M (fst A T) (snd A T ≫ x'))) →
      ∃ N : LB (A ⊗ Y).left, N.IsLB ∧ Triv (ev N (1 : Y ⟶ A) (𝟙 Y)) ∧ LBIso M (ev N (fst A X) (snd A X ≫ q))
def KerOfPullInj : Prop :=
  ∀ (k : Type) [Field k] (A A' : Over (Sp k)) [GrpObj A] [GrpObj A'], IsAbelianScheme A → IsAbelianScheme A' →
    ∀ q : A ⟶ A', IsMonHom q → IsFinite q.left → Flat q.left → Surjective q.left →
    (∀ (T : Over (Sp k)) (N : LB (A' ⊗ T).left), N.IsLB → IsAdditive N →
      Triv (ev N (fst A T ≫ q) (snd A T)) → Triv N) →
    ∀ (T : Over (Sp k)) (x : T ⟶ A), x ≫ q = 1 → x = 1
def Construct : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → ∀ L : LB A.left, L.IsLB → Out.RelAmple A L →
    ∃ (B : Over (Sp R)) (_ : GrpObj B) (P : LB (A ⊗ B).left), IsAbelianScheme B ∧
      SmoothOfRelativeDimension g B.hom ∧ PreDual A B P
def LeftZeroField : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (A B : Over (Sp k)) [GrpObj A] [GrpObj B] (g : ℕ), IsAbelianScheme A →
    IsAbelianScheme B → SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g B.hom →
    ∀ P : LB (A ⊗ B).left, PreDual A B P → LeftZero A B P
def LeftZeroNoeth : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A B : Over (Sp R)) [GrpObj A] [GrpObj B] (g : ℕ),
    IsAbelianScheme A → IsAbelianScheme B → SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g B.hom →
    ∀ P : LB (A ⊗ B).left, PreDual A B P → LeftZero A B P
def PolModel : Prop :=
  ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → ∀ L : LB A.left, L.IsLB → Out.RelAmple A L →
    ∃ (R₀ : Type) (_ : CommRing R₀) (σ : R₀ →+* R) (A₀ : Over (Sp R₀)) (_ : GrpObj A₀) (φ : A.left ⟶ A₀.left)
      (L₀ : LB A₀.left), IsNoetherianRing R₀ ∧ IsAbelianScheme A₀ ∧ SmoothOfRelativeDimension g A₀.hom ∧
      IsGrpPullback A A₀ (spMap σ) φ ∧ L₀.IsLB ∧ Out.RelAmple A₀ L₀
def KTrivModel : Prop :=
  ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → ∀ L : LB A.left, L.IsLB → Out.KTriv A L →
    ∃ (R₀ : Type) (_ : CommRing R₀) (σ : R₀ →+* R) (A₀ : Over (Sp R₀)) (_ : GrpObj A₀) (φ : A.left ⟶ A₀.left)
      (L₀ : LB A₀.left), IsNoetherianRing R₀ ∧ IsAbelianScheme A₀ ∧ SmoothOfRelativeDimension g A₀.hom ∧
      IsGrpPullback A A₀ (spMap σ) φ ∧ L₀.IsLB ∧ Out.KTriv A₀ L₀ ∧ LBIso L (L₀.pull φ)
def DualPol : Prop :=
  ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → ∀ L : LB A.left, L.IsLB → Out.RelAmple A L →
    ∃ (B : Over (Sp R)) (_ : GrpObj B) (P : LB (A ⊗ B).left), IsAbelianScheme B ∧
      SmoothOfRelativeDimension g B.hom ∧ IsDual A B P ∧ IsDual B A (swap P)
def KTrivDual : Prop :=
  ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → ∀ L : LB A.left, L.IsLB → Out.KTriv A L → IsDual A A (abelian₂ A L)
end PositivityTheory.ObstructionTrivialLocus


