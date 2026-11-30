-- Prove2me | Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T02:05:59.392079+00:00
-- url     : https://prove2.me/theorems/58e64be7-b0ec-5c6d-b1fe-4fe757ff81fd
-- title:
--   Primitive Structure Sheaf Deg Two Vanish
-- statement:
--   Definitions and structural lemmas for Primitive Structure Sheaf Deg Two Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimitiveStructureSheafDegTwoVanish.lean

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CechDR_IsPull1_smul
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CechDR_IsPull2_smul
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Obs
section Ext
variable {R₀ : Type} [CommRing R₀] (R₁ : Type) [CommRing R₁] [Algebra R₀ R₁]
variable {C C' : Type} [Category.{0} C] [Category.{0} C']
abbrev extHom {B B' : Type} [CommRing B] [Algebra R₀ B] [CommRing B'] [Algebra R₀ B'] (φ : B →ₐ[R₀] B') :
    R₁ ⊗[R₀] B →ₐ[R₁] R₁ ⊗[R₀] B' := Algebra.TensorProduct.map (AlgHom.id R₁ R₁) φ
@[reducible] def ext (F : C ⥤ CommAlgCat.{0} R₀) : C ⥤ CommAlgCat.{0} R₁ where
  obj T := CommAlgCat.of R₁ (R₁ ⊗[R₀] F.obj T)
  map a := CommAlgCat.ofHom (extHom R₁ (mp F a))
  map_id T := by
    ext x
    simp [extHom, mp_id]
  map_comp a b := by
    ext x
    simp [extHom, mp_comp]
variable {F : C ⥤ CommAlgCat.{0} R₀} {F' : C' ⥤ CommAlgCat.{0} R₀}
def coefHom (n : CoefMap (RingHom.id R₀) F F') (T : C') : F.obj (n.G.obj T) →ₐ[R₀] F'.obj T :=
  { n.α T with
    commutes' := fun r ↦ by
      have := n.smul T r 1
      simpa [Algebra.algebraMap_eq_smul_one] using this }
def extMap (n : CoefMap (RingHom.id R₀) F F') : CoefMap (RingHom.id R₁) (ext R₁ F) (ext R₁ F') where
  G := n.G
  α T := (extHom R₁ (coefHom n T) : R₁ ⊗[R₀] F.obj (n.G.obj T) →+* R₁ ⊗[R₀] F'.obj T)
  naturality {T T'} a b := by
    change extHom R₁ (coefHom n T') (extHom R₁ (mp F (n.G.map a)) b) = extHom R₁ (mp F' a) (extHom R₁ (coefHom n T) b)
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp only [Algebra.TensorProduct.map_tmul]; exact congrArg _ (n.naturality a y)
    | add x y hx hy => simp only [map_add, hx, hy]
  smul T r b := map_smul (extHom R₁ (coefHom n T)) r b
variable {X X' : Scheme.{0}} {s : X ⟶ Sp R₀} {s' : X' ⟶ Sp R₀} {φ : X' ⟶ X}
def IsExtendedPullbackDegOne (h : φ ≫ s = s' ≫ spMap (RingHom.id R₀)) (c : CatCoh.H1 (ext R₁ (OAff s)))
    (c' : CatCoh.H1 (ext R₁ (OAff s'))) : Prop :=
  (extMap R₁ (pairPull h)).pull1 c = (extMap R₁ (pairRes φ s')).pull1 c'
def IsExtendedPullbackDegTwo (h : φ ≫ s = s' ≫ spMap (RingHom.id R₀)) (c : CatCoh.H2 (ext R₁ (OAff s)))
    (c' : CatCoh.H2 (ext R₁ (OAff s'))) : Prop :=
  (extMap R₁ (pairPull h)).pull2 c = (extMap R₁ (pairRes φ s')).pull2 c'
def IsPullbackH2Structure {R' : Type} [CommRing R'] {t : X' ⟶ Sp R'} {σ : R₀ →+* R'} (h : φ ≫ s = t ≫ spMap σ)
    (c : CatCoh.H2 (OAff s)) (c' : CatCoh.H2 (OAff t)) : Prop :=
  (pairPull h).pull2 c = (pairRes φ t).pull2 c'
end Ext
theorem overW {R₀ : Type} [CommRing R₀] {A B : Over (Sp R₀)} (f : A ⟶ B) :
    f.left ≫ B.hom = A.hom ≫ spMap (RingHom.id R₀) := by
  rw [Cris.spMap_id, Category.comp_id]; exact Over.w f
variable {R R₀ : Type} [CommRing R] [CommRing R₀]
structure Aug (I : Ideal R) (π : R →+* R₀) (R₁ : Type) [CommRing R₁] [Algebra R₀ R₁] where

  q : R₁ →ₐ[R₀] R₀

  k : R₁ →+ R
  mem : ∀ y, k y ∈ I
  smul : ∀ (r : R) (y : R₁), k (π r • y) = r * k y
  one : k 1 = 0
  sq : ∀ y y', q y = 0 → q y' = 0 → y * y' = 0
  inj : ∀ y, q y = 0 → k y = 0 → y = 0
  surj : ∀ i ∈ I, ∃ y, q y = 0 ∧ k y = i
variable {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
def Aug.KerQ (α : Aug I π R₁) {B₀ : Type} [CommRing B₀] [Algebra R₀ B₀] (y : R₁ ⊗[R₀] B₀) : Prop :=
  Algebra.TensorProduct.map α.q (AlgHom.id R₀ B₀) y = 0
def Aug.IsSig (α : Aug I π R₁) {B B₀ : Type} [CommRing B] [Algebra R B] [CommRing B₀] [Algebra R₀ B₀] (p : B →+* B₀)
    (σ : R₁ ⊗[R₀] B₀ →+ B) : Prop :=
  ∀ (y : R₁) (b : B), σ (y ⊗ₜ p b) = α.k y • b
variable {C C' : Type} [Category.{0} C] [Category.{0} C']
structure Pre (I : Ideal R) (π : R →+* R₀) (F : C ⥤ CommAlgCat.{0} R₀) : Type 1 where

  B : C → CommAlgCat.{0} R

  p : ∀ T, B T →+* F.obj T
  semi : ∀ T, SemiHom π (p T)
  surj : ∀ T, Function.Surjective (p T)
  ker : ∀ T b, p T b = 0 ↔ b ∈ I.map (algebraMap R (B T))
  smooth : ∀ T, Algebra.Smooth R (B T)

  ρ : ∀ {T T' : C}, (T ⟶ T') → (B T →ₐ[R] B T')
  nat : ∀ {T T' : C} (a : T ⟶ T') (b : B T), p T' (ρ a b) = mp F a (p T b)
namespace Pre
variable {F : C ⥤ CommAlgCat.{0} R₀} {F' : C' ⥤ CommAlgCat.{0} R₀}
def IsFun (L : Pre I π F) : Prop :=
  ∀ ⦃T T' T'' : C⦄ (a : T ⟶ T') (b : T' ⟶ T'') (x : L.B T), L.ρ (a ≫ b) x = L.ρ b (L.ρ a x)
def restrict (L : Pre I π F) (G : C' ⥤ C) : Pre I π (G ⋙ F) where
  B T := L.B (G.obj T)
  p T := L.p (G.obj T)
  semi T := L.semi _
  surj T := L.surj _
  ker T := L.ker _
  smooth T := L.smooth _
  ρ a := L.ρ (G.map a)
  nat a b := L.nat (G.map a) b
def IsObs (L : Pre I π F) (θ : ∀ (T T' T'' : C) (_ : T ⟶ T') (_ : T' ⟶ T''), Ω[F.obj T⁄R₀] →+ L.B T'') : Prop :=
  ∀ (T T' T'' : C) (a : T ⟶ T') (b : T' ⟶ T''), IsTheta I (L.p T) ((L.ρ b).comp (L.ρ a)) (L.ρ (a ≫ b)) (θ T T' T'' a b)
def IsOb2 (L : Pre I π F) (α : Aug I π R₁) (w : Glob1 F) (c : CatCoh.H2 (ext R₁ F)) : Prop :=
  ∃ (θ : ∀ (T T' T'' : C) (_ : T ⟶ T') (_ : T' ⟶ T''), Ω[F.obj T⁄R₀] →+ L.B T'')
    (σ : ∀ T, R₁ ⊗[R₀] F.obj T →+ L.B T) (z : Z2 (ext R₁ F)),
    L.IsObs θ ∧ (∀ T, α.IsSig (L.p T) (σ T)) ∧ c = H2.mk _ z ∧
      ∀ (T T' T'' : C) (a : T ⟶ T') (b : T' ⟶ T''),
        α.KerQ (B₀ := F.obj T'') (z.1 T T' T'' a b) ∧ σ T'' (z.1 T T' T'' a b) = θ T T' T'' a b (w.1 T)
def IsLift (L : Pre I π F) (L' : Pre I π F') (n : CoefMap (RingHom.id R₀) F F')
    (l : ∀ T : C', L.B (n.G.obj T) →ₐ[R] L'.B T) : Prop :=
  ∀ T b, L'.p T (l T b) = n.α T (L.p _ b)
def IsNat (L : Pre I π F) (L' : Pre I π F') (n : CoefMap (RingHom.id R₀) F F')
    (l : ∀ T : C', L.B (n.G.obj T) →ₐ[R] L'.B T) : Prop :=
  ∀ ⦃T T' : C'⦄ (a : T ⟶ T') (b : L.B (n.G.obj T)), L'.ρ a (l T b) = l T' (L.ρ (n.G.map a) b)
def IsOb1 (L : Pre I π F) (L' : Pre I π F') (n : CoefMap (RingHom.id R₀) F F')
    (l : ∀ T : C', L.B (n.G.obj T) →ₐ[R] L'.B T) (α : Aug I π R₁) (w : Glob1 F) (c : CatCoh.H1 (ext R₁ F')) : Prop :=
  ∃ (κ : ∀ (T T' : C') (_ : T ⟶ T'), Ω[F.obj (n.G.obj T)⁄R₀] →+ L'.B T')
    (σ : ∀ T, R₁ ⊗[R₀] F'.obj T →+ L'.B T) (z : Z1 (ext R₁ F')),
    (∀ (T T' : C') (a : T ⟶ T'), IsTheta I (L.p (n.G.obj T)) ((L'.ρ a).comp (l T)) ((l T').comp (L.ρ (n.G.map a)))
      (κ T T' a)) ∧ (∀ T, α.IsSig (L'.p T) (σ T)) ∧ c = H1.mk _ z ∧
      ∀ (T T' : C') (a : T ⟶ T'), α.KerQ (B₀ := F'.obj T') (z.1 T T' a) ∧ σ T' (z.1 T T' a) = κ T T' a (w.1 _)
end Pre
def ofSys {X₀ : Scheme.{0}} {s₀ : X₀ ⟶ Sp R₀} (S : Sys I π s₀) : Pre I π (OAff s₀) where
  B U := S.F.obj U
  p := S.p
  semi := S.semi
  surj := S.surj
  ker := S.ker
  smooth := S.smooth
  ρ a := mp S.F a
  nat a b := S.nat a b
theorem Pre.IsFun.restrict {F : C ⥤ CommAlgCat.{0} R₀} {L : Pre I π F} (h : L.IsFun) (G : C' ⥤ C) :
    (L.restrict G).IsFun := fun _ _ _ a b x ↦ by
  change L.ρ (G.map (a ≫ b)) x = L.ρ (G.map b) (L.ρ (G.map a) x)
  rw [G.map_comp]; exact h _ _ x
def pairPre {X₀ Y₀ : Scheme.{0}} {s₀ : X₀ ⟶ Sp R₀} (S : Sys I π s₀) (φ : X₀ ⟶ Y₀) : Pre I π (OPair φ s₀) :=
  (ofSys S).restrict (pairFst φ)
def FormSt : Prop :=
  ∀ (R₀ : Type) [CommRing R₀] (A : Over (Sp R₀)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
    Par A.hom ∧ Module.Projective R₀ (GlobForm A.hom) ∧
      ∀ (w : GlobForm A.hom) (wm w₁ w₂ : GlobForm (A ⊗ A).hom), IsPullForm (overW μ[A]) w wm →
        IsPullForm (overW (fst A A)) w w₁ → IsPullForm (overW (snd A A)) w w₂ → wm = w₁ + w₂
def PrimitiveStructureSheafDegTwoVanish : Prop :=
  ∀ (R₀ : Type) [CommRing R₀] (A : Over (Sp R₀)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
    ∀ (c : CatCoh.H2 (OAff A.hom)) (c₁ c₂ : CatCoh.H2 (OAff (A ⊗ A).hom)), IsPullbackH2Structure (overW μ[A]) c (c₁ + c₂) →
      IsPullbackH2Structure (overW (fst A A)) c c₁ → IsPullbackH2Structure (overW (snd A A)) c c₂ → c = 0
def AxesVanishingStructureSheafDegOne : Prop :=
  ∀ (R₀ : Type) [CommRing R₀] (A : Over (Sp R₀)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
    ∀ c : HO1 (A ⊗ A).hom, IsPullO (overW (lift (𝟙 A) 1)) c 0 → IsPullO (overW (lift 1 (𝟙 A))) c 0 → c = 0
def PrimitiveExtendedDegTwoVanish : Prop :=
  ∀ (R₀ R₁ : Type) [CommRing R₀] [CommRing R₁] [Algebra R₀ R₁] (q : R₁ →ₐ[R₀] R₀), (∀ y y', q y = 0 → q y' = 0 → y * y' = 0) →
    ∀ (A : Over (Sp R₀)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
    ∀ (c : CatCoh.H2 (ext R₁ (OAff A.hom))) (c₁ c₂ : CatCoh.H2 (ext R₁ (OAff (A ⊗ A).hom))),
      IsExtendedPullbackDegTwo R₁ (overW μ[A]) c (c₁ + c₂) → IsExtendedPullbackDegTwo R₁ (overW (fst A A)) c c₁ → IsExtendedPullbackDegTwo R₁ (overW (snd A A)) c c₂ → c = 0
def AxesVanishingExtendedDegOne : Prop :=
  ∀ (R₀ R₁ : Type) [CommRing R₀] [CommRing R₁] [Algebra R₀ R₁] (q : R₁ →ₐ[R₀] R₀), (∀ y y', q y = 0 → q y' = 0 → y * y' = 0) →
    ∀ (A : Over (Sp R₀)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
    ∀ c : CatCoh.H1 (ext R₁ (OAff (A ⊗ A).hom)), IsExtendedPullbackDegOne R₁ (overW (lift (𝟙 A) 1)) c 0 →
      IsExtendedPullbackDegOne R₁ (overW (lift 1 (𝟙 A))) c 0 → c = 0
def UnobDim : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ^ 2 = 0 → ∀ (R₀ : Type) [CommRing R₀] (π : R →+* R₀),
    Function.Surjective π → RingHom.ker π = I →
    ∀ (A₀ : Over (Sp R₀)) [GrpObj A₀] (g : ℕ), IsAbelianScheme A₀ → SmoothOfRelativeDimension g A₀.hom →
      ∃ (A : Over (Sp R)) (_ : GrpObj A) (i : A₀.left ⟶ A.left), IsGrpPullback A₀ A (spMap π) i ∧ IsAbelianScheme A
end GlobalTheory.Obs


