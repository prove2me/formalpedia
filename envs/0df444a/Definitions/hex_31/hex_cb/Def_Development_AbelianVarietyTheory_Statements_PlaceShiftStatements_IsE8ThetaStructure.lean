-- Prove2me | Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsE8ThetaStructure
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsE8ThetaStructure
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T17:23:00.157484+00:00
-- url     : https://prove2.me/theorems/31cbab04-bea9-5031-a6fb-9b506284790a
-- title:
--   Is E8 Theta Structure
-- statement:
--   Definitions and structural lemmas for Is E8 Theta Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/IsE8ThetaStructure.lean

import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SiegMin
def ThetaOn {S : Scheme.{0}} (G : Over S) (L : LB G.left) (δ : LB S) : Prop :=
  δ.IsLB ∧ ∃ σ : (CechPic.tens L (δ.pull G.hom)).Sec,
    ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ S), ∃ (y : Sp K ⟶ G.left) (j : (CechPic.tens L (δ.pull G.hom)).ι),
      y ≫ G.hom = x ∧ valF y _ (σ.f j) ≠ 0
def SameAbPart {S : Scheme.{0}} (G : Over S) [GrpObj G] {K : Type} [Field K] (x y : Sp K ⟶ S) : Prop :=
  ∃ (E E' : SplitExt (Sp K)) (φ : E.B ≅ E'.B), E.IsGt ((Over.pullback x).obj G) ∧ E'.IsGt ((Over.pullback y).obj G) ∧
    Module.finrank ℤ E.X = Module.finrank ℤ E'.X ∧ IsMonHom φ.hom
def IsFormBundleOn {X S T : Scheme.{0}} {A : Over X} (P : LB (G2 A).left) {G H : Over S} (U : S.Opens) (α : T ⟶ A.left)
    (e : T ⟶ G.left) {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ) (pr : Fin r → (H ⟶ G)) (L : LB H.left) : Prop :=
  ∃ (p : Fin r → ((H.hom ⁻¹ᵁ U).toScheme ⟶ T)) (q : Fin r × Fin r → ((H.hom ⁻¹ᵁ U).toScheme ⟶ (G2 A).left)),
    (∀ u, p u ≫ e = (H.hom ⁻¹ᵁ U).ι ≫ (pr u).left) ∧
    (∀ uv, q uv ≫ (fst A A).left = p uv.1 ≫ α ∧ q uv ≫ (snd A A).left = p uv.2 ≫ α) ∧
    LBIso (L.pull (H.hom ⁻¹ᵁ U).ι) (LB.LinComb P q fun uv => W uv.1 uv.2)
def IsE8ThetaStructure {X S T : Scheme.{0}} {A : Over X} (P : LB (G2 A).left) (G : Over S) [GrpObj G] (U : S.Opens)
    (α : T ⟶ A.left) (e : T ⟶ G.left) (δ : LB S) : Prop :=
  ∃ (W : Matrix (Fin 8) (Fin 8) ℤ) (H : Over S) (_ : GrpObj H) (_ : IsCommMonObj H) (pr : Fin 8 → (H ⟶ G)) (L : RigLB H),
    IsE8 W ∧ (∀ u, IsMonHom (pr u)) ∧ (∀ (Y : Over S) (y : Fin 8 → (Y ⟶ G)), ∃! x : Y ⟶ H, ∀ u, x ≫ pr u = y u) ∧
    L.IsSymmetric ∧ Nonempty (CubicalStr H L) ∧ IsFormBundleOn P U α e W pr L.L ∧ ThetaOn H L.L δ
def MinSt : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ n : ℕ, 3 ≤ n → Odd n → ∀ F : SFam g n (zetaAway n),
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp (cycAway n)) (i : F.X ⟶ Z) (_ : IsOpenImmersion i) (OZ : LB Z)
      (o' : Type) (_ : CommRing o') (β : cycAway n →+* o') (S' : Scheme.{0}) (s' : S' ⟶ Sp o') (U : S'.Opens)
      (c : U.toScheme ⟶ F.X) (π : S' ⟶ Z) (G : Over S') (_ : GrpObj G) (e : pullback F.univ.A.hom c ⟶ G.left)
      (δ : LB S') (N : ℕ),
      (IsProjOver z ∧ IsNormalScheme Z ∧ i ≫ z = F.s ∧ Dense (Set.range i) ∧ OZ.IsLB ∧ IsAmpleLB OZ) ∧
      (β.Finite ∧ Function.Injective β ∧ IsProjOver s' ∧ IsNormalScheme S' ∧ Dense (U : Set S') ∧ IsFinite c ∧
        Surjective c ∧ U.ι ≫ π = c ≫ i ∧ π ⁻¹' Set.range i = U ∧ π ≫ z = s' ≫ spMap β ∧ Surjective π) ∧
      (IsSemiAbelian G ∧ IsCommMonObj G ∧ SmoothOfRelativeDimension g G.hom ∧
        IsGrpPullback ((Over.pullback c).obj F.univ.A) G U.ι e ∧ abLocus G = U) ∧
      (1 ≤ N ∧ IsE8ThetaStructure F.univ.P G U (pullback.fst F.univ.A.hom c) e δ ∧ LBIso (OZ.pull π) (lbPow δ N)) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x y : Sp K ⟶ S'), x ≫ π = y ≫ π → SameAbPart G x y
end GlobalTheory.SiegMin


