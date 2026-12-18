-- Prove2me | Definitions.hex_6f.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_GalOfKer
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_GalOfKer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T05:02:56.690205+00:00
-- url     : https://prove2.me/theorems/6fb5eb65-0a1a-5769-a23d-8469ac655e6f
-- title:
--   Gal Of Ker
-- statement:
--   Definitions and structural lemmas for Gal Of Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/GalOfKer.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_91.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_BaseOnto
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranslA
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibre
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_FlagBundle_tower
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_22.hex_83.Thm_GlobalTheory_LevActs_eta_nsmul
import Theorems.hex_5e.hex_70.Thm_GlobalTheory_LevelPoints_eta_nsmul
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_LogDR_IsNabla_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_dd.hex_de.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_add
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_25.hex_37.Thm_GlobalTheory_UPel_HT_GenCmp_genericObject_kernelCondition
import Theorems.hex_2a.hex_fa.Thm_GlobalTheory_UPel_HT_HeckeAd_IsTranslA_eta
import Theorems.hex_6a.hex_bb.Thm_GlobalTheory_UPel_HT_Hecke_IsHecke_eta
import Theorems.hex_de.hex_e8.Thm_GlobalTheory_UPoinc_UOrdGe_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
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
import Theorems.hex_20.hex_77.Thm_P2M_UpperTheory_Reformulated_B_FiniteTypeDescent_main__3dbb7f300c14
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
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.G3 (sp)
open GlobalTheory.UPel.HT.HeckeAd (IsTranslA heckeSubA)
open scoped TensorProduct
namespace UpperTheory.Gal.FiniteEtaleModels
def Sys (G : GDatum) (ℓ : ℕ) (f : ℕ → G.La →+ G.La) (u : ℕ → ℤ) (c κ : ℕ) : Prop :=
  (∀ n, 0 < n → n.Coprime ℓ → ∀ (a : G.O) (x : G.La), ∃ z, f n (a • x) = a • f n x + n • z) ∧
  (∀ n m, 0 < n → 0 < m → (n * m).Coprime ℓ → (∀ x, ∃ z, f (n * m) x = f n x + n • z) ∧ (n : ℤ) ∣ u (n * m) - u n) ∧
  (∀ n, 0 < n → n.Coprime ℓ → IsCoprime (u n) (n : ℤ) ∧ ∀ x y, (n : ℤ) ∣ G.EF (f n x) (f n y) - c * u n * G.EF x y) ∧
  (∀ n, 0 < n → n.Coprime ℓ → ∀ x, ∃ y z, f n y = κ • x + n • z)
structure Reind {q : ℕ} [Fact q.Prime] (D : Datum q) (𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)) (β : D.La → D.La) : Prop where
  add : ∀ x y, β (x + y) - (β x + β y) ∈ wSub D 𝔟₁ 1
  lin : ∀ (c : D.O) x, β (c • x) - c • β x ∈ wSub D 𝔟₁ 1
  ker : ∀ y, β y ∈ wSub D 𝔟₁ 1 ↔ y ∈ wSub D 𝔟₂ 1
  onto : ∀ x, (∀ c ∈ 𝔟₂, algebraMap (𝓞 D.F) D.O c • x ∈ wSub D 𝔟₁ 1) → ∃ y, x - β y ∈ wSub D 𝔟₁ 1
section
variable {q : ℕ} [Fact q.Prime] {D : Datum q} {R R' : Type} [CommRing R] [CommRing R'] [Algebra ℚ R'] {b : Base D R}
  {gb : GBase D.toG R'} {S' : Scheme.{0}} {s' : S' ⟶ Sp R'} {M : ℕ}
@[reducible] def low (o : GObj gb M s') (N c : ℕ) (e : M = N * c) (hM : 0 < M) : GObj gb N s' :=
  { o with
    eta := fun x => o.eta (c • x)
    eta_add := fun x y => by rw [smul_add, o.eta_add]
    eta_lin := fun a x => by rw [smul_comm, o.eta_lin]
    eta_ker := fun x => by subst e; rw [smul_comm, smul_smul, o.eta_ker]
    geom := fun K _ _ x β hx => by
      subst e
      obtain ⟨I, hI⟩ := o.geom K x β hx
      refine ⟨I, fun y => ?_⟩
      rw [o.eta_nsmul, MonObj.comp_pow, hI, I.tower N c (Nat.pos_of_mul_pos_right hM) (Nat.pos_of_mul_pos_left hM)] }
@[reducible] def ob {β : R →+* R'} (hm : Match b gb β) (o : GObj gb M s') (N c : ℕ) (e : M = N * c) (hM : 0 < M) :
    Obj b N (s' ≫ spMap β) :=
  GenCmp.toObj hm.1 hm.2 (low o N c e hM) (GenCmp.genericObject_kernelCondition _)
end
def DictP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (h : G.GAf) (κ c' : ℕ), 0 < κ → κ.Coprime p → c'.Coprime p →
    Integ L h → (∀ v ∈ LaHat D, ∃ v' ∈ LaHat D, L.actG h v' = κ • v) →
    (∃ t t' : AfP p, IsIntAf t ∧ IsIntAf t' ∧ t * t' = 1 ∧
      (((h : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : (AfP p)ˣ) : AfP p) = (c' : AfP p) * t) →
    ∃ (f : ℕ → D.La →+ D.La) (u : ℕ → ℤ) (c : ℕ), c * c' = κ ^ 2 ∧ Sys D.toG p f u c κ ∧
      ∀ n, 0 < n → n.Coprime p → ∀ x, ∃ w ∈ LaHat D, κ • L.actG h⁻¹ (inAf D x) = inAf D (f n x) + n • w
def SysExt : Prop :=
  ∀ (G : GDatum) (p : ℕ), p.Prime → ∀ (f : ℕ → G.La →+ G.La) (u : ℕ → ℤ) (c c' κ : ℕ), c * c' = κ ^ 2 → c'.Coprime p → Sys G p f u c κ →
    ∃ (f' : ℕ → G.La →+ G.La) (u' : ℕ → ℤ), Sys G 1 f' u' c κ ∧ ∀ n, 0 < n → n.Coprime p → ∀ x, ∃ z, f' n x = f n x + n • z
def TrEtaK : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
    (h : G.GAf) (X : Scheme.{0}) (s : X ⟶ Sp R) (M₁ M₂ : Lv p) (o' : GObj gb M₁.1 s) (o : GObj gb M₂.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ →
    ∀ (n κ c₁ c₂ : ℕ), M₁.1 = n * κ * c₁ → M₂.1 = n * c₂ → ∀ x y : D.La,
    (∃ v ∈ LaHat D, L.actG h (inAf D x) = κ • inAf D y + (n * κ) • v) → o'.eta (c₁ • x) ≫ ψ = o.eta (c₂ • y)
def TrKer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
    (h : G.GAf) (X : Scheme.{0}) (s : X ⟶ Sp R) (M₁ M₂ : Lv p) (o' : GObj gb M₁.1 s) (o : GObj gb M₂.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ →
    ∀ (n κ c₁ : ℕ), M₁.1 = n * κ * c₁ → (∀ v ∈ LaHat D, ∃ v' ∈ LaHat D, L.actG h v' = κ • v) → ∀ f : D.La →+ D.La,
    (∀ x, ∃ w ∈ LaHat D, κ • L.actG h⁻¹ (inAf D x) = inAf D (f x) + (n * κ) • w) →
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Sp Ω ⟶ X) (g : Over.mk z ⟶ o'.A), g ≫ ψ = 1 → g ^ κ = 1 →
      ∃ x, g = toUnit (Over.mk z) ≫ o'.eta (c₁ • n • f x)
def GalOfKer : Prop :=
  ∀ (S : Scheme.{0}) (A B : Over S) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B], IsAbelianScheme A → IsAbelianScheme B →
    ∀ (ψ : A ⟶ B) (ψ' : B ⟶ A) (κ : ℕ), IsMonHom ψ → IsMonHom ψ' → ψ ≫ ψ' = (𝟙 A) ^ κ → ψ' ≫ ψ = (𝟙 B) ^ κ → IsUnit ((κ : ℕ) : Γ(S, ⊤)) →
    ∀ H : Subgroup (𝟙_ (Over S) ⟶ A), Finite H → (∀ g ∈ H, g ≫ ψ = 1) →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Sp Ω ⟶ S), ∀ g ∈ H, toUnit (Over.mk z) ≫ g = 1 → g = 1) →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Sp Ω ⟶ S) (g : Over.mk z ⟶ A), g ≫ ψ = 1 → ∃ g₀ ∈ H, g = toUnit (Over.mk z) ≫ g₀) →
    GlobalTheory.ZM.IsGaloisCover H (fun g => (Hecke.transl g.1).left) ψ.left
def TrPull : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R : Type) [CommRing R] (b : Base D R) (f : D.La →+ D.La) (c k N : ℕ) (S S' : Scheme.{0}) (s : S ⟶ Sp R) (s' : S' ⟶ Sp R) (j : S' ⟶ S)
    (o : Obj b (N * k) s) (o' : Obj b N s) (ψ : o.A ⟶ o'.A) (o₁ : Obj b (N * k) s') (o₁' : Obj b N s') (m : ObjMap o₁ o j) (m' : ObjMap o₁' o' j),
    IsTranslA f c k N o o' ψ → ∃ ψ₁ : o₁.A ⟶ o₁'.A, IsTranslA f c k N o₁ o₁' ψ₁ ∧ ψ₁.left ≫ m'.φ = m.φ ≫ ψ.left
def TrSame : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R : Type) [CommRing R] (b : Base D R) (f : D.La →+ D.La) (c k N : ℕ) (S : Scheme.{0}) (s : S ⟶ Sp R)
    (o : Obj b (N * k) s) (o₁ o₂ : Obj b N s) (ψ₁ : o.A ⟶ o₁.A) (ψ₂ : o.A ⟶ o₂.A), IsTranslA f c k N o o₁ ψ₁ → IsTranslA f c k N o o₂ ψ₂ →
    ∃ m : ObjMap o₁ o₂ (𝟙 S), ψ₁.left ≫ m.φ = ψ₂.left
def LevTr : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R : Type) [CommRing R] (b : Base D R) (f : D.La →+ D.La) (c k N : ℕ) (𝔟 : Ideal (𝓞 D.F)), k.Coprime q → (∃ e : ℕ, ((q ^ e : ℕ) : 𝓞 D.F) ∈ 𝔟) →
    ∀ (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b (N * k) s) (o' : Obj b N s) (ψ : o.A ⟶ o'.A) (lv : D.La → (𝟙_ (Over S) ⟶ o.A)),
    IsTranslA f c k N o o' ψ → IsEtLev o 𝔟 1 lv → IsEtLev o' 𝔟 1 fun y => lv y ≫ ψ
def LevRe : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)) (β : D.La → D.La), 𝔟₁ ≤ 𝔟₂ → Reind D 𝔟₁ 𝔟₂ β →
    ∀ (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b N s) (lv : D.La → (𝟙_ (Over S) ⟶ o.A)), IsEtLev o 𝔟₁ 1 lv → IsEtLev o 𝔟₂ 1 fun y => lv (β y)
def BetaH : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (h : G.GAf) (κ n : ℕ), 0 < n → n.Coprime p → n.Coprime κ →
    Integ L h → (∀ v ∈ LaHat D, ∃ v' ∈ LaHat D, L.actG h v' = κ • v) →
    ∃ g : D.La →+ D.La, (∀ (a : D.O) x, ∃ z, g (a • x) = a • g x + n • z) ∧ (∀ x z, g x = n • z → ∃ v, x = n • v) ∧
      (∀ x, ∃ y z, g y = x + n • z) ∧ ∀ x, ∃ v ∈ LaHat D, L.actG h (inAf D (g x)) = inAf D x + n • v
def BetaLat : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)) (n m₁ : ℕ) (a₁ a₂ : 𝓞 D.F), 0 < n → 0 < m₁ → 𝔟₁ ≤ 𝔟₂ →
    IsGen a₁ (n * m₁) 𝔟₁ → IsGen a₂ n 𝔟₂ → ∀ g : D.La →+ D.La, (∀ (a : D.O) x, ∃ z, g (a • x) = a • g x + n • z) →
    (∀ x z, g x = n • z → ∃ v, x = n • v) → (∀ x, ∃ y z, g y = x + n • z) →
    ∃ β : D.La → D.La, Reind D 𝔟₁ 𝔟₂ β ∧ ∀ y, ∃ z, m₁ • g (algebraMap (𝓞 D.F) D.O a₂ • y) = algebraMap (𝓞 D.F) D.O a₁ • β y + (n * m₁) • z
def NumSplit : Prop :=
  ∀ (A : Type) [CommRing A] [IsDedekindDomain A] [CharZero A] (𝔟₁ 𝔟₂ : Ideal A) (M₁ M₂ Q : ℕ) (a₁ a₂ : A), 0 < M₁ → 0 < M₂ → 𝔟₁ ≤ 𝔟₂ →
    IsGen a₁ M₁ 𝔟₁ → IsGen a₂ M₂ 𝔟₂ → (Q : A) ∈ 𝔟₁ →
    ∃ (n m₁ m₂ : ℕ) (a : A), n ∣ Q ∧ M₁ = n * m₁ ∧ M₂ = n * m₂ ∧ a₂ = (m₂ : A) * a ∧ IsGen a n 𝔟₂
def CoreA : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R R' : Type) [CommRing R] [CommRing R'] [Algebra ℚ R'] (b : Base D R) (gb : GBase D.toG R')
    (β : R →+* R') (hm : Match b gb β) (N κ c : ℕ) (𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)) (E₁ : EtModel b (N * κ) 𝔟₁ 1) (E₂ : EtModel b N 𝔟₂ 1),
    IsLocallyNoetherian E₁.X → 3 ≤ N → N.Coprime q → κ.Coprime q → c ∣ κ ^ 2 → 𝔟₁ ≤ 𝔟₂ → (∃ e : ℕ, ((q ^ e : ℕ) : 𝓞 D.F) ∈ 𝔟₁) →
    ∀ (f : ℕ → D.La →+ D.La) (u : ℕ → ℤ), Sys D.toG q f u c κ → ∀ ρ : D.La → D.La, Reind D 𝔟₁ 𝔟₂ ρ →
    ∀ (X : Scheme.{0}) (s : X ⟶ Sp R') (M₁ M₂ c₁ c₂ : ℕ) (a₁ a₂ : 𝓞 D.F) (e₁ : M₁ = N * κ * c₁) (e₂ : M₂ = N * c₂) (h₁ : 0 < M₁) (h₂ : 0 < M₂),
    IsGen a₂ M₂ 𝔟₂ → ∀ (o₁ : GObj gb M₁ s) (o₂ : GObj gb M₂ s) (ψ : o₁.A ⟶ o₂.A),
    IsTranslA (f (N * κ)) c κ N (ob hm o₁ (N * κ) c₁ e₁ h₁) (ob hm o₂ N c₂ e₂ h₂) ψ →
    (∀ y, o₁.eta (algebraMap (𝓞 D.F) D.O a₁ • ρ y) ≫ ψ = o₂.eta (algebraMap (𝓞 D.F) D.O a₂ • y)) →
    ∀ (C₁ : Cls E₁ β o₁ c₁ a₁) (C₂ : Cls E₂ β o₂ c₂ a₂),
    ∃ (t : E₁.X ⟶ E₂.X) (Φ : E₁.univ.A.left ⟶ E₂.univ.A.left), t ≫ E₂.s = E₁.s ∧ Φ ≫ E₂.univ.A.hom = E₁.univ.A.hom ≫ t ∧
      C₁.j ≫ t = C₂.j ∧ C₁.m.φ ≫ Φ = ψ.left ≫ C₂.m.φ
end UpperTheory.Gal.FiniteEtaleModels


