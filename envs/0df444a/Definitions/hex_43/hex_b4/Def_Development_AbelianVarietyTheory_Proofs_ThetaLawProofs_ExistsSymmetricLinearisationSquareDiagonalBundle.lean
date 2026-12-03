-- Prove2me | Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundle
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T07:51:38.481158+00:00
-- url     : https://prove2.me/theorems/43b4ba1a-abee-5fbf-8700-2a81f16d71db
-- title:
--   Exists Symmetric Linearisation Square Diagonal Bundle
-- statement:
--   Definitions and structural lemmas for Exists Symmetric Linearisation Square Diagonal Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSymmetricLinearisationSquareDiagonalBundle.lean

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
namespace GlobalTheory.SymLin
section Alg
def bas {n : ℕ} (i : Fin n) : Multiplicative (Fin n → ZMod 2) := Multiplicative.ofAdd (Pi.single i 1)
theorem mul_self_eq {n : ℕ} (c : Multiplicative (Fin n → ZMod 2)) : c * c = 1 :=
  funext fun i => CharTwo.add_self_eq_zero (c.toAdd i)
theorem exists_hom.{u} {n : ℕ} {G : Type u} [Monoid G] (g : Fin n → G) (h₁ : ∀ i, g i * g i = 1)
    (h₂ : ∀ i k, Commute (g i) (g k)) : ∃ Φ : Multiplicative (Fin n → ZMod 2) →* G, ∀ i, Φ (bas i) = g i := by
  let ϕ : ∀ i : Fin n, Multiplicative (ZMod 2) →* G := fun i =>
    { toFun := fun a => g i ^ a.toAdd.val
      map_one' := pow_zero _
      map_mul' := fun a b => by
        have h : g i ^ 2 = 1 := (pow_two _).trans (h₁ i)
        rw [toAdd_mul, ZMod.val_add, ← pow_add, pow_eq_pow_mod (a.toAdd.val + b.toAdd.val) h] }
  have hc : Pairwise fun i k => ∀ x y, Commute (ϕ i x) (ϕ k y) := fun i k _ x y => (h₂ i k).pow_pow _ _
  refine ⟨(MonoidHom.noncommPiCoprod ϕ hc).comp
    (MulEquiv.piMultiplicative fun _ : Fin n => ZMod 2).toMonoidHom, fun i => ?_⟩
  have e : (MulEquiv.piMultiplicative fun _ : Fin n => ZMod 2) (bas i) = Pi.mulSingle i (Multiplicative.ofAdd 1) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [bas]
    · simp [bas, hk]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MonoidHom.noncommPiCoprod_mulSingle]
  exact pow_one _
theorem hom_ext.{u} {n : ℕ} {G : Type u} [Monoid G] {Φ Ψ : Multiplicative (Fin n → ZMod 2) →* G}
    (h : ∀ i, Φ (bas i) = Ψ (bas i)) (c : Multiplicative (Fin n → ZMod 2)) : Φ c = Ψ c := by
  have key : ∀ a : Fin n → ZMod 2, Φ (Multiplicative.ofAdd a) = Ψ (Multiplicative.ofAdd a) := fun a => by
    induction a using Pi.single_induction with
    | zero => exact (map_one Φ).trans (map_one Ψ).symm
    | add f g hf hg => rw [ofAdd_add, map_mul, map_mul, hf, hg]
    | single i m =>
      fin_cases m
      · show Φ (Multiplicative.ofAdd (Pi.single i 0)) = Ψ (Multiplicative.ofAdd (Pi.single i 0))
        rw [Pi.single_zero, ofAdd_zero, map_one, map_one]
      · exact h i
  exact key c.toAdd
theorem exists_cocycle.{u} {n : ℕ} {N : Type u} [CommGroup N] (ρ : Multiplicative (Fin n → ZMod 2) →* Monoid.End N)
    (Q : Multiplicative (Fin n → ZMod 2) → N → Prop) (q₁ : Q 1 1)
    (qm : ∀ c c' f f', Q c f → Q c' f' → Q (c * c') (f * ρ c f')) (w : Fin n → N) (hw : ∀ i, Q (bas i) (w i))
    (h₁ : ∀ i, w i * ρ (bas i) (w i) = 1) (h₂ : ∀ i k, w i * ρ (bas i) (w k) = w k * ρ (bas k) (w i)) :
    ∃ u : Multiplicative (Fin n → ZMod 2) → N, (∀ c, Q c (u c)) ∧ ∀ c c', u (c * c') = u c * ρ c (u c') := by
  let op : Multiplicative (Fin n → ZMod 2) → N → Multiplicative (Fin n → ZMod 2) × Function.End N :=
    fun c f => (c, fun g => f * ρ c g)
  have om : ∀ c c' f f', op c f * op c' f' = op (c * c') (f * ρ c f') := fun c c' f f' =>
    Prod.ext rfl (funext fun g => by
      show f * ρ c (f' * ρ c' g) = f * ρ c f' * ρ (c * c') g
      rw [map_mul (ρ c), map_mul ρ, _root_.mul_assoc]; rfl)
  have o₁ : op 1 1 = 1 := Prod.ext rfl (funext fun g => by
      show 1 * ρ 1 g = g
      rw [map_one, _root_.one_mul]; rfl)
  let S : Submonoid (Multiplicative (Fin n → ZMod 2) × Function.End N) :=
    { carrier := {p | ∃ f, Q p.1 f ∧ p = op p.1 f}
      one_mem' := ⟨1, q₁, o₁.symm⟩
      mul_mem' := by
        rintro p p' ⟨f, hf, e⟩ ⟨f', hf', e'⟩
        exact ⟨_, qm _ _ _ _ hf hf', (congrArg₂ (· * ·) e e').trans (om _ _ _ _)⟩ }
  obtain ⟨Φ, hΦ⟩ := exists_hom (G := S) (fun i => ⟨op (bas i) (w i), w i, hw i, rfl⟩)
    (fun i => Subtype.ext ((om (bas i) (bas i) (w i) (w i)).trans (by rw [mul_self_eq, h₁]; exact o₁)))
    (fun i k => Subtype.ext ((om (bas i) (bas k) (w i) (w k)).trans
      (by rw [mul_comm (bas i), h₂]; exact (om (bas k) (bas i) (w k) (w i)).symm)))
  have e : ∀ c, (Φ c).1.1 = c := hom_ext (Φ := (MonoidHom.fst _ _).comp (S.subtype.comp Φ)) (Ψ := MonoidHom.id _)
    fun i => congrArg (fun p : S => p.1.1) (hΦ i)
  choose u hu hu' using fun c => (Φ c).2
  simp only [e] at hu hu'
  refine ⟨u, hu, fun c c' => ?_⟩
  have := (hu' (c * c')).symm.trans ((congrArg Subtype.val (map_mul Φ c c')).trans
    ((congrArg₂ (· * ·) (hu' c) (hu' c')).trans (om _ _ _ _)))
  simpa [op] using congrArg (fun p => p.2 1) this
end Alg
section Values
variable {X X' Y Y' Y'' : Scheme.{0}}
abbrev Vals (M : LB X) (Y : Scheme.{0}) : Type 1 :=
  ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y) (z : Z) (_ : {J // Good M z J}), (Z.presheaf.stalk z)ˣ
variable {M : LB X}
def vals {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ} (t : LB.Gen (LB.LinComb M φ ε)) : Vals M Y :=
  fun _ r z J => val t r z J.1
def pl (h : Y' ⟶ Y) : Vals M Y →* Vals M Y' := MonoidHom.mk' (fun f Z r => f Z (r ≫ h)) fun _ _ => rfl
def uv (M : LB X) (Y : Scheme.{0}) : Γ(Y, ⊤)ˣ →* Vals M Y :=
  MonoidHom.mk' (fun a _ r z _ => gm r z ⊤ a) fun a b => by
    funext Z r z J
    exact map_mul _ _ _
open FreeAbelianGroup in

def Rep (M : LB X) (D : FreeAbelianGroup (Y ⟶ X)) (f : Vals M Y) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (t : LB.Gen (LB.LinComb M φ ε)),
    t.IsGen ∧ ∑ k, ε k • of (φ k) = D ∧ vals t = f
open FreeAbelianGroup
theorem Rep.inv {D : FreeAbelianGroup (Y ⟶ X)} {f : Vals M Y} (h : Rep M D f) : Rep M (-D) f⁻¹ := by
  obtain ⟨K, _, φ, ε, t, ht, rfl, rfl⟩ := h
  refine ⟨K, inferInstance, _, _, LB.invGen M _ _ t, DVR.invGen_isGen _ _ _ _ ht, by simp, ?_⟩
  funext Z r z J
  exact val_inv _ _
theorem Rep.pull {D : FreeAbelianGroup (Y ⟶ X)} {f : Vals M Y} (h : Rep M D f) (g : Y' ⟶ Y) :
    Rep M (FreeAbelianGroup.map (g ≫ ·) D) (pl g f) := by
  obtain ⟨K, _, φ, ε, t, ht, rfl, rfl⟩ := h
  refine ⟨K, inferInstance, _, _, LB.pullGen M _ _ t g, DVR.pullGen_isGen _ _ _ _ ht _, by simp, ?_⟩
  funext Z r z J
  exact val_pull J.2 _ _ _
def dn (M : LB X) (F : X' ⟶ X) (δ : ℤ) (Y : Scheme.{0}) :
    Vals (LB.LinComb M (K := PUnit) (fun _ => F) (fun _ => δ)) Y →* Vals M Y :=
  MonoidHom.mk' (fun f Z r z I => f Z r z ⟨fun χ _ => I.1 (χ ≫ F), fun χ => Set.mem_iInter.2 fun _ => I.2 (χ ≫ F)⟩)
    fun _ _ => rfl
end Values
section Core
open FreeAbelianGroup GlobalTheory.CechPic
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
omit [IsCommMonObj A] in

abbrev tr (h : 𝟙_ (Over S) ⟶ A) : A ⟶ A := (toUnit A ≫ h) * 𝟙 A
end Core
end GlobalTheory.SymLin


