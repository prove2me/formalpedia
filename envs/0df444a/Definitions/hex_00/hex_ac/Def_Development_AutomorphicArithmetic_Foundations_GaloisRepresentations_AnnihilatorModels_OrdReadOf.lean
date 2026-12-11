-- Prove2me | Definitions.hex_00.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_OrdReadOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_OrdReadOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:00.13924+00:00
-- url     : https://prove2.me/theorems/00ac5dfc-0b83-5776-a8e1-8108fa59c333
-- title:
--   Ord Read Of
-- statement:
--   Definitions and structural lemmas for Ord Read Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/OrdReadOf.lean

import Mathlib
import Definitions.hex_65.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_FrobKill
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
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
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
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
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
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
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory.IwLevel (InSub IsIsogDeg)
open GlobalTheory.AbDual (evc IsAdditive swap)
attribute [local instance] Ideal.Quotient.field
namespace UpperTheory.Gal.crystallineComparison.Mod
def LiftPt : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)] (B : Type) [CommRing B] [Algebra V B]
    [Module.Finite V B] [Module.Free V B] (χ : B →+* IsLocalRing.ResidueField V), χ.comp (algebraMap V B) = IsLocalRing.residue V →
    ∃ z : B →ₐ[V] V, (IsLocalRing.residue V).comp z.toRingHom = χ
def ResClosed : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)], IsAlgClosed (IsLocalRing.ResidueField V)
def SplitAlg : Prop :=
  ∀ (κ B Λ : Type) [Field κ] [CommRing B] [Algebra κ B] [Module.Finite κ B] [CommRing Λ] [IsLocalRing Λ] [Algebra κ Λ],
    Nat.card (B →ₐ[κ] κ) = Module.finrank κ B → ∀ (ε : Λ →ₐ[κ] κ) (g : B →ₐ[κ] Λ), g = (Algebra.ofId κ Λ).comp (ε.comp g)
def RingHomog : Prop :=
  ∀ (κ B : Type) [Field κ] [IsAlgClosed κ] [CommRing B] [Algebra κ B] [Module.Finite κ B] (ε₀ : B →ₐ[κ] κ)
    [(RingHom.ker ε₀.toRingHom).IsPrime], (∀ ε : B →ₐ[κ] κ, ∃ τ : B ≃ₐ[κ] B, ε₀.comp τ.toAlgHom = ε) →
    Module.finrank κ B = Nat.card (B →ₐ[κ] κ) * Module.finrank κ (Localization.AtPrime (RingHom.ker ε₀.toRingHom))
def CotanOne : Prop :=
  ∀ (κ B : Type) [Field κ] [CommRing B] [Algebra κ B] (ε : B →ₐ[κ] κ) (v₀ : B →ₐ[κ] DualNumber κ),
    (∀ v : B →ₐ[κ] DualNumber κ, (TrivSqZeroExt.fstHom κ κ κ).comp v = ε → ∃ c : κ, ∀ x, (v x).snd = c * (v₀ x).snd) →
    ∃ t ∈ RingHom.ker ε.toRingHom, RingHom.ker ε.toRingHom ≤ Ideal.span {t} ⊔ RingHom.ker ε.toRingHom ^ 2
def ChainLoc : Prop :=
  ∀ (κ Λ : Type) [Field κ] [CommRing Λ] [IsLocalRing Λ] [Algebra κ Λ] [Module.Finite κ Λ] (ε : Λ →ₐ[κ] κ) (t : Λ),
    IsLocalRing.maximalIdeal Λ = Ideal.span {t} → ∀ (J : Ideal Λ) (q : ℕ), Module.finrank κ (Λ ⧸ J) = q → J = Ideal.span {t ^ q}
def ChainRing : Prop :=
  ∀ (κ B B' Λ : Type) [Field κ] [CommRing B] [Algebra κ B] [Module.Finite κ B] [CommRing B'] [Algebra κ B'] [CommRing Λ] [IsLocalRing Λ]
    [Algebra κ Λ] (π : B →ₐ[κ] B') (ε' : B' →ₐ[κ] κ) [(RingHom.ker ε'.toRingHom).IsPrime] (q : ℕ), Function.Surjective π →
    Module.finrank κ (Localization.AtPrime (RingHom.ker ε'.toRingHom)) = q →
    (∃ t ∈ RingHom.ker (ε'.comp π).toRingHom,
      RingHom.ker (ε'.comp π).toRingHom ≤ Ideal.span {t} ⊔ RingHom.ker (ε'.comp π).toRingHom ^ 2) →
    ∀ (εΛ : Λ →ₐ[κ] κ) (g : B →ₐ[κ] Λ), εΛ.comp g = ε'.comp π →
      ((∀ x, π x = 0 → g x = 0) ↔ ∀ x, ε' (π x) = 0 → g x ^ q = 0)
def RedPts : Prop :=
  ∀ (k H X : Type) [Field k] [Finite k] [AddCommGroup H] [Module k H] [Module.Finite k H] (C : Submodule k H) (ρ : H → X),
    (∀ a b, ρ a = ρ b ↔ a - b ∈ C) → ∀ D : Submodule k H,
    Nat.card (ρ '' (D : Set H)) = Nat.card k ^ Module.finrank k (D.map C.mkQ) ∧
      ∀ D' : Submodule k H, D.map C.mkQ = D'.map C.mkQ → ρ '' (D : Set H) = ρ '' (D' : Set H)
def OrdReadOf : Prop :=
  ∀ (q n : ℕ) (P : Type) (F : P → P) (I : Fin (n + 1) → Type) (v : ∀ j, I j → P) (k H : Type) [Field k] [Finite k] [AddCommGroup H]
    [Module k H] [Module.Finite k H] (C : Submodule k H) (e : ∀ j, I j ≃ Gr k H j), Nat.card k = q → Module.finrank k H = n →
    Module.finrank k C = 1 →
    (∀ j z z', ¬ C ≤ (e j z).1 → ¬ C ≤ (e j z').1 → (e j z).1.map C.mkQ = (e j z').1.map C.mkQ → v j z = v j z') →
    (∀ (j j' : Fin (n + 1)) z z', (j : ℕ) = j' + 1 → C ≤ (e j z).1 → ¬ C ≤ (e j' z').1 →
      (e j z).1.map C.mkQ = (e j' z').1.map C.mkQ → v j z = F (v j' z')) → OrdRead q n F v
def GrCard : Prop :=
  ∀ (k H : Type) [Field k] [AddCommGroup H] [Module k H] [Module.Finite k H] (n j : ℕ), Module.finrank k H = n →
    Nat.card (Gr k H j) = Nat.card (Gr k (Fin n → k) j)
def AlgOf : Prop :=
  ∀ (S K : Scheme.{0}) (h : K ⟶ S), IsFinite h → Flat h → ∀ (V : Type) [CommRing V] [IsLocalRing V] (z : Sp V ⟶ S),
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra V B) (k : Sp B ⟶ K), Module.Finite V B ∧ Module.Free V B ∧
      IsPullback k (spMap (algebraMap V B)) h z
def LiftFF : Prop :=
  ∀ (S K : Scheme.{0}) (h : K ⟶ S), IsFinite h → Flat h →
    ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)] (z : Sp V ⟶ S)
      (g : Sp (IsLocalRing.ResidueField V) ⟶ K), g ≫ h = resPt V ≫ z → ∃ g' : Sp V ⟶ K, g' ≫ h = z ∧ resPt V ≫ g' = g
def ValPtsX : Prop :=
  ∀ (S K : Scheme.{0}) (h : K ⟶ S), IsProper h → ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (z : Sp V ⟶ S),
    (∀ g g' : Sp V ⟶ K, g ≫ h = z → g' ≫ h = z →
      spMap (algebraMap V (FractionRing V)) ≫ g = spMap (algebraMap V (FractionRing V)) ≫ g' → g = g') ∧
    ∀ g : Sp (FractionRing V) ⟶ K, g ≫ h = spMap (algebraMap V (FractionRing V)) ≫ z →
      ∃ g' : Sp V ⟶ K, g' ≫ h = z ∧ spMap (algebraMap V (FractionRing V)) ≫ g' = g
def RepOfFF : Prop :=
  ∀ (κ : Type) [Field κ] (A : Over (Sp κ)) (P : ∀ T : Over (Sp κ), (T ⟶ A) → Prop), RepFF A P → ∃ d, RepAlg A P d
def FFRead : Prop :=
  ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → ∀ (P : ∀ T : Over S, (T ⟶ A) → Prop), RepFF A P →
    ∀ c : ℕ, (∀ T g, P T g → g ^ c = 1) →
    ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)], (c : V) ≠ 0 → ∀ (z : Sp V ⟶ S)
      (A' : Over (Sp (IsLocalRing.ResidueField V))) (φ : A'.left ⟶ A.left), IsPullback φ A'.hom A.hom (resPt V ≫ z) →
    ∀ P' : ∀ T : Over (Sp (IsLocalRing.ResidueField V)), (T ⟶ A') → Prop,
      (∀ T (g : T ⟶ A') (g₀ : Over.mk (T.hom ≫ resPt V ≫ z) ⟶ A), g₀.left = g.left ≫ φ → (P' T g ↔ P _ g₀)) →
      RepAlg A' P' (Nat.card {g : Over.mk (spMap (algebraMap V (FractionRing V)) ≫ z) ⟶ A // P _ g})
def KillLocal : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (A A' : Over (Sp κ)) [GrpObj A] [GrpObj A'] (χ : A ⟶ A'), IsMonHom χ →
    ∀ (P : ∀ T : Over (Sp κ), (T ⟶ A) → Prop) (d : ℕ), RepAlg A P d → IsSub A P →
    (∀ g : 𝟙_ (Over (Sp κ)) ⟶ A, P _ g → g ≫ χ = 1) →
    (∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra κ Λ] (ε : Λ →ₐ[κ] κ) (g : algPt κ Λ ⟶ A), P _ g → Inf ε g → g ≫ χ = 1) →
    ∀ T g, P T g → g ≫ χ = 1
def InfE : Prop :=
  ∀ (κ : Type) [Field κ] (A : Over (Sp κ)) [GrpObj A] (P : ∀ T : Over (Sp κ), (T ⟶ A) → Prop) (d : ℕ), RepAlg A P d →
    Nat.card {g : 𝟙_ (Over (Sp κ)) ⟶ A // P _ g} = d →
    ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra κ Λ] (ε : Λ →ₐ[κ] κ) (g : algPt κ Λ ⟶ A), P _ g → Inf ε g → g = 1
def RepHomog : Prop :=
  ∀ (κ : Type) [Field κ] (A : Over (Sp κ)) [GrpObj A] (P : ∀ T : Over (Sp κ), (T ⟶ A) → Prop), IsSub A P →
    ∀ (B : Type) [CommRing B] [Algebra κ B] (i : algPt κ B ⟶ A), Mono i → (∀ T g, InSub i g ↔ P T g) →
    Nat.card (B →ₐ[κ] κ) = Nat.card {g : 𝟙_ (Over (Sp κ)) ⟶ A // P _ g} ∧
    ∃ ε₀ : B →ₐ[κ] κ, Inf ε₀ i ∧ ∀ ε : B →ₐ[κ] κ, ∃ τ : B ≃ₐ[κ] B, ε₀.comp τ.toAlgHom = ε
def FrobRing : Prop :=
  ∀ (p f : ℕ) (hp : p.Prime) (κ : Type) [Field κ] [CharP κ p] (A : Over (Sp κ)) [GrpObj A] (B Λ : Type) [CommRing B] [Algebra κ B]
    [CommRing Λ] [Algebra κ Λ] (i : algPt κ B ⟶ A), Mono i → ∀ ε₀ : B →ₐ[κ] κ, Inf ε₀ i → ∀ (ν : B →ₐ[κ] Λ) (g : algPt κ Λ ⟶ A),
    g.left = spMap ν.toRingHom ≫ i.left → (FrobKill p f hp g ↔ ∀ x, ε₀ x = 0 → ν x ^ p ^ f = 0)
def InfW : Prop :=
  ∀ (p f : ℕ) (hp : p.Prime) (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] (A : Over (Sp κ)) [GrpObj A]
    (P P' : ∀ T : Over (Sp κ), (T ⟶ A) → Prop) (d d' : ℕ), RepAlg A P (p ^ f * d) → IsSub A P →
    Nat.card {g : 𝟙_ (Over (Sp κ)) ⟶ A // P _ g} = d → 0 < d → RepAlg A P' d' → (∀ T g, P T g → P' T g) → TanLe A P' →
    ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra κ Λ] (ε : Λ →ₐ[κ] κ) (g : algPt κ Λ ⟶ A), P' _ g → Inf ε g →
      (P _ g ↔ FrobKill p f hp g)
def DivC : Prop :=
  ∀ (S : Scheme.{0}) (A B : Over S) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B], IsAbelianScheme A → ∀ c : ℕ, 0 < c →
    (∀ h : A ⟶ B, IsMonHom h → (∀ (T : Over S) (g : T ⟶ A), g ^ c = 1 → g ≫ h = 1) → ∃ ν : A ⟶ B, IsMonHom ν ∧ ν ^ c = h) ∧
    ∀ ν ν' : A ⟶ B, IsMonHom ν → IsMonHom ν' → ν ^ c = ν' ^ c → ν = ν'
def TorsFree : Prop :=
  ∀ (k : Type) [Field k] (A B : Over (Sp k)) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B], IsAbelianScheme A →
    IsAbelianScheme B → ∀ (L : LB (A ⊗ B).left) (hL : L.IsLB), IsAdditive L → IsAdditive (swap L) → ∀ c : ℕ, 0 < c →
    c • GlobalTheory.CechPic.cls L hL = 0 → GlobalTheory.CechPic.cls L hL = 0
def ConstSub : Prop :=
  ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A], IsSeparated A.hom → ∀ (Γ : Subgroup (𝟙_ (Over (Sp K)) ⟶ A)), Finite Γ →
    ∃ (G : Over (Sp K)) (_ : GrpObj G) (i : G ⟶ A), IsMonHom i ∧ Mono i ∧ IsFinite G.hom ∧ Etale G.hom ∧
      IsIsogDeg (toUnit G) (Nat.card Γ) ∧ (∀ g : 𝟙_ (Over (Sp K)) ⟶ A, InSub i g ↔ g ∈ Γ) ∧
      (∀ α : A ⟶ A, (∀ g ∈ Γ, g ≫ α = 1) → i ≫ α = 1) ∧ ∀ α : A ⟶ A, (∀ g ∈ Γ, g ≫ α ∈ Γ) → ∃ ν : G ⟶ G, ν ≫ i = i ≫ α
def FrobHom : Prop :=
  ∀ (p f : ℕ) (hp : p.Prime) (κ : Type) [Field κ] [CharP κ p] (φ : κ →+* κ), (∀ a, φ a = a ^ p ^ f) →
    ∀ (A A' : Over (Sp κ)) [GrpObj A] [GrpObj A'] (ψ : A'.left ⟶ A.left), IsGrpPullback A' A (spMap φ) ψ →
    ∀ h : (p : Γ(A.left, ⊤)) = 0, ∃ F : A ⟶ A', IsMonHom F ∧ F.left ≫ ψ = GlobalTheory.SS.FrobField.absFrob A.left p f hp h ∧
      ∀ (T : Over (Sp κ)) (g : T ⟶ A), g ≫ F = 1 ↔ FrobKill p f hp g
def FrobFin : Prop :=
  ∀ (p f : ℕ) (hp : p.Prime) (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] (X : Scheme.{0}) (s : X ⟶ Sp κ), LocallyOfFiniteType s →
    ∀ h : (p : Γ(X, ⊤)) = 0, IsFinite (GlobalTheory.SS.FrobField.absFrob X p f hp h) ∧ Surjective (GlobalTheory.SS.FrobField.absFrob X p f hp h)
def PicFrob : Prop :=
  ∀ (p f : ℕ) (hp : p.Prime) (X : Scheme.{0}) (h : (p : Γ(X, ⊤)) = 0) (c : GlobalTheory.CechPic.Pic X),
    GlobalTheory.CechPic.pull (GlobalTheory.SS.FrobField.absFrob X p f hp h) c = (p ^ f) • c
def GenDown : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (X Y : Scheme.{0}) (s : X ⟶ Sp O)
    (h : Y ⟶ X), Flat h → ∀ y : Y, GenPt (fn (h ≫ s) ϖ) y → s (h y) = IsLocalRing.closedPoint O ∧
      ∀ z' : X, s z' = IsLocalRing.closedPoint O → z' ⤳ h y → z' = h y
end UpperTheory.Gal.crystallineComparison.Mod


