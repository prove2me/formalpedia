-- Prove2me | Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:31:14.105943+00:00
-- url     : https://prove2.me/theorems/6ab0f417-fa8f-5c6b-8f7e-a65791214589
-- title:
--   Is Box Gen Of Section
-- statement:
--   Definitions and structural lemmas for Is Box Gen Of Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBoxGenOfSection.lean

import Mathlib
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProdUnif
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Definitions.hex_8f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsFunctional
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_85.hex_f2.Thm_GlobalTheory_PowUnif_EvenAlong_stalk
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
namespace GlobalTheory.ProdUnif
section Vals
variable {X X₁ X₂ Z : Scheme.{0}} {M : LB X} {M₁ : LB X₁} {M₂ : LB X₂} {f₁ : X ⟶ X₁} {f₂ : X ⟶ X₂}
def om (w : LB.Iso M (extLB M₁ M₂ f₁ f₂)) (z : Z) (J₁ : (Z ⟶ X₁) → M₁.ι) (J₂ : (Z ⟶ X₂) → M₂.ι)
    (J : (Z ⟶ X) → M.ι) (ψ : Z ⟶ X) : (Z.presheaf.stalk z)ˣ :=
  gm ψ z _ (w.s (extIdx (f₁ := f₁) (f₂ := f₂) (J₁ (ψ ≫ f₁)) (J₂ (ψ ≫ f₂)), J ψ))
variable {K : Type} [Fintype K] {Y Y₁ Y₂ : Scheme.{0}}
def IsBoxGen (w : LB.Iso M (extLB M₁ M₂ f₁ f₂)) {φ : K → (Y ⟶ X)} {φ₁ : K → (Y₁ ⟶ X₁)} {φ₂ : K → (Y₂ ⟶ X₂)}
    {ε : K → ℤ} (h₁ : Y ⟶ Y₁) (h₂ : Y ⟶ Y₂) (t : LB.Gen (LB.LinComb M φ ε)) (t₁ : LB.Gen (LB.LinComb M₁ φ₁ ε))
    (t₂ : LB.Gen (LB.LinComb M₂ φ₂ ε)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ : (Z ⟶ X₁) → M₁.ι) (J₂ : (Z ⟶ X₂) → M₂.ι) (J : (Z ⟶ X) → M.ι),
    Good M₁ z J₁ → Good M₂ z J₂ → Good M z J →
    (∏ a, om w z J₁ J₂ J (r ≫ φ a) ^ ε a) * val t r z J = val t₁ (r ≫ h₁) z J₁ * val t₂ (r ≫ h₂) z J₂
def IsBoxSec (w : LB.Iso M (extLB M₁ M₂ f₁ f₂)) {φ : K → (Y ⟶ X)} {φ₁ : K → (Y₁ ⟶ X₁)} {φ₂ : K → (Y₂ ⟶ X₂)}
    {ε : K → ℤ} (h₁ : Y ⟶ Y₁) (h₂ : Y ⟶ Y₂) (s : LB.Sec (LB.LinComb M φ ε)) (s₁ : LB.Sec (LB.LinComb M₁ φ₁ ε))
    (s₂ : LB.Sec (LB.LinComb M₂ φ₂ ε)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ : (Z ⟶ X₁) → M₁.ι) (J₂ : (Z ⟶ X₂) → M₂.ι) (J : (Z ⟶ X) → M.ι),
    Good M₁ z J₁ → Good M₂ z J₂ → Good M z J →
    (∏ a, om w z J₁ J₂ J (r ≫ φ a) ^ ε a).val * sval s r z J = sval s₁ (r ≫ h₁) z J₁ * sval s₂ (r ≫ h₂) z J₂
end Vals
section Core
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.SumDeg
variable {X X₁ X₂ Z : Scheme.{0}} {M : LB X} {M₁ : LB X₁} {M₂ : LB X₂} {f₁ : X ⟶ X₁} {f₂ : X ⟶ X₂}
  {K : Type} [Fintype K] {Y Y₁ Y₂ : Scheme.{0}}
variable {φ : K → (Y ⟶ X)} {φ₁ : K → (Y₁ ⟶ X₁)} {φ₂ : K → (Y₂ ⟶ X₂)} {ε : K → ℤ} {h₁ : Y ⟶ Y₁} {h₂ : Y ⟶ Y₂}
end Core
section Sq
variable {B B₁ B₂ G G₁ G₂ T T₁ T₂ : Scheme.{0}} {M : LB B} {M₁ : LB B₁} {M₂ : LB B₂} {L : LB G} {L₁ : LB G₁}
  {L₂ : LB G₂} {b₁ : B ⟶ B₁} {b₂ : B ⟶ B₂} {g₁ : G ⟶ G₁} {g₂ : G ⟶ G₂} {p : T ⟶ B} {f : T ⟶ G} {p₁ : T₁ ⟶ B₁}
  {f₁ : T₁ ⟶ G₁} {p₂ : T₂ ⟶ B₂} {f₂ : T₂ ⟶ G₂}
def BoxSq (wM : LB.Iso M (extLB M₁ M₂ b₁ b₂)) (wL : LB.Iso L (extLB L₁ L₂ g₁ g₂)) (we : LB.Iso (L.pull f) (M.pull p))
    (we₁ : LB.Iso (L₁.pull f₁) (M₁.pull p₁)) (we₂ : LB.Iso (L₂.pull f₂) (M₂.pull p₂)) (h₁ : T ⟶ T₁) (h₂ : T ⟶ T₂) :
    Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) (J₁ : (Z ⟶ B₁) → M₁.ι) (J₂ : (Z ⟶ B₂) → M₂.ι) (J : (Z ⟶ B) → M.ι)
    (N₁ : (Z ⟶ G₁) → L₁.ι) (N₂ : (Z ⟶ G₂) → L₂.ι) (N : (Z ⟶ G) → L.ι),
    Good M₁ z J₁ → Good M₂ z J₂ → Good M z J → Good L₁ z N₁ → Good L₂ z N₂ → Good L z N →
    om wM z J₁ J₂ J (r ≫ p) * gw we r z (J (r ≫ p)) (fun _ => N (r ≫ f)) =
      gw we₁ (r ≫ h₁) z (J₁ ((r ≫ p) ≫ b₁)) (fun _ => N₁ ((r ≫ f) ≫ g₁)) *
        gw we₂ (r ≫ h₂) z (J₂ ((r ≫ p) ≫ b₂)) (fun _ => N₂ ((r ≫ f) ≫ g₂)) * om wL z N₁ N₂ N (r ≫ f)
end Sq
section Rel
end Rel
section Str
variable {S : Scheme.{0}}
abbrev CubGen (A : Over S) [GrpObj A] [IsCommMonObj A] (L : LB A.left) := LB.Gen (LB.LinComb L (thφ A (x3 A)) thε)
abbrev SymGen (A : Over S) [GrpObj A] (L : LB A.left) :=
  LB.Gen (LB.LinComb L (K := Fin 2) ![(ι[A]).left, 𝟙 A.left] ![1, -1])
variable {A A₁ A₂ : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj A₁] [IsCommMonObj A₁] [GrpObj A₂] [IsCommMonObj A₂]
  {L : LB A.left} {L₁ : LB A₁.left} {L₂ : LB A₂.left}
def StrBox (a₁ : A ⟶ A₁) (a₂ : A ⟶ A₂) (w : LB.Iso L (extLB L₁ L₂ a₁.left a₂.left))
    (r : LB.Gen (L.pull (eSec A))) (r₁ : LB.Gen (L₁.pull (eSec A₁))) (r₂ : LB.Gen (L₂.pull (eSec A₂)))
    (c : CubGen A L) (c₁ : CubGen A₁ L₁) (c₂ : CubGen A₂ L₂) (s : SymGen A L) (s₁ : SymGen A₁ L₁)
    (s₂ : SymGen A₂ L₂) : Prop :=
  w.IsGen ∧ IsBoxGen w (𝟙 _) (𝟙 _) r r₁ r₂ ∧ IsBoxGen w (a₁ ⊗ₘ a₁ ⊗ₘ a₁).left (a₂ ⊗ₘ a₂ ⊗ₘ a₂).left c c₁ c₂ ∧
    IsBoxGen w a₁.left a₂.left s s₁ s₂
end Str
section Level
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]
def TMul (D : DegPre R) {T : Over (Sp R)} (P : T ⟶ D.P.A)
    (t : ∀ χ : D.X, LB.Gen (LB.LinComb D.P.L (D.Oφ P χ) Oinvε)) : Prop :=
  ∀ χ χ' : D.X, LB.Gen.Corr D.P.L _ _ _ _
    (LB.mulGen D.P.L _ _ _ _ (t (χ + χ'))
      (LB.pullGen D.P.L (thφ D.P.A (x3 D.P.A)) thε D.cub.t (lift (toUnit _ ≫ D.c χ) (lift (toUnit _ ≫ D.c χ') P)).left))
    (LB.mulGen D.P.L _ _ _ _ (t χ) (t χ'))
def CubAlong (I : Ideal R) (D : DegPre R) (e : ℕ) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (L : LB G.left)
    (c : LB.Gen (Theta G L)) (P : (Over.map (thick R I e)).obj (thickObj R I e G) ⟶ D.P.A)
    (w : LB.Iso (L.pull (fstG I e G).left) (D.P.L.pull P.left)) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
    (x : Fin 3 → (T ⟶ thickObj R I e G)) (jL : thK → L.ι) (jM : thK → D.P.L.ι),
    LB.Coh L (fun k => (lift ((Over.map (thick R I e)).map (x 0) ≫ fstG I e G)
      (lift ((Over.map (thick R I e)).map (x 1) ≫ fstG I e G)
        ((Over.map (thick R I e)).map (x 2) ≫ fstG I e G))).left ≫ thφ G (x3 G) k) jL →
    LB.Coh D.P.L (fun k => (lift ((Over.map (thick R I e)).map (x 0) ≫ P)
      (lift ((Over.map (thick R I e)).map (x 1) ≫ P)
        ((Over.map (thick R I e)).map (x 2) ≫ P))).left ≫ thφ D.P.A (x3 D.P.A) k) jM →
    ∀ (V : T.left.Opens)
      (hB : V ≤ (lift ((Over.map (thick R I e)).map (x 0) ≫ P)
        (lift ((Over.map (thick R I e)).map (x 1) ≫ P)
          ((Over.map (thick R I e)).map (x 2) ≫ P))).left ⁻¹ᵁ (Theta D.P.A D.P.L).U jM)
      (hG : V ≤ (lift ((Over.map (thick R I e)).map (x 0) ≫ fstG I e G)
        (lift ((Over.map (thick R I e)).map (x 1) ≫ fstG I e G)
          ((Over.map (thick R I e)).map (x 2) ≫ fstG I e G))).left ⁻¹ᵁ (Theta G L).U jL)
      (hw : ∀ k : thK, V ≤ (psum (thickObj R I e G) x k.down).left ⁻¹ᵁ
        ((D.P.L.pull P.left).U (fun _ => jM k) ⊓ (L.pull (fstG I e G).left).U (fun _ => jL k))),
      res hB (pullU _ _ (D.cub.t.s jM)) =
        (∏ k : thK, res (hw k) (pullU (psum (thickObj R I e G) x k.down).left _
          (w.s (fun _ => jM k, fun _ => jL k))) ^ thε k) *
        res hG (pullU _ _ (c.s jL))
def IsBoxFam₂ {D D₁ D₂ : DegPre R} (p₁ : D.P.A ⟶ D₁.P.A) (p₂ : D.P.A ⟶ D₂.P.A) (q₁ : D.X →+ D₁.X) (q₂ : D.X →+ D₂.X)
    (w : LB.Iso D.P.L (extLB D₁.P.L D₂.P.L p₁.left p₂.left)) (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ)
    (E : Fam D F k) (E₁ : Fam D₁ F k) (E₂ : Fam D₂ F k) : Prop :=
  ∀ α : D.X, IsBoxSec w (TF (R := R) F ◁ p₁).left (TF (R := R) F ◁ p₂).left (E.s α) (E₁.s (q₁ α)) (E₂.s (q₂ α))
end Level
end GlobalTheory.ProdUnif


