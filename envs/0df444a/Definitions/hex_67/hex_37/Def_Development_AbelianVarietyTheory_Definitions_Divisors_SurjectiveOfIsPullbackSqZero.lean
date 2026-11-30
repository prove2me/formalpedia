-- Prove2me | Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T01:56:33.348755+00:00
-- url     : https://prove2.me/theorems/673712e8-6c5b-5c84-9d86-0e0857cbe375
-- title:
--   Surjective Of Is Pullback Sq Zero
-- statement:
--   Definitions and structural lemmas for Surjective Of Is Pullback Sq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SurjectiveOfIsPullbackSqZero.lean

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CechDR_IsPull1_smul
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CechDR_IsPull2_smul
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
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


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
namespace GlobalTheory.LiftSys
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {X₀ : Scheme.{0}}
structure Sys (I : Ideal R) (π : R →+* R₀) (s₀ : X₀ ⟶ Sp R₀) : Type 1 where

  F : AffOp X₀ ⥤ CommAlgCat.{0} R

  p : ∀ U : AffOp X₀, F.obj U →+* Sec s₀ U.unop.1
  semi : ∀ U, SemiHom π (p U)
  nat : ∀ {U V : AffOp X₀} (a : U ⟶ V) (b : F.obj U), p V (mp F a b) = mp (OAff s₀) a (p U b)
  surj : ∀ U, Function.Surjective (p U)
  ker : ∀ U b, p U b = 0 ↔ b ∈ I.map (algebraMap R (F.obj U))
  smooth : ∀ U, Algebra.Smooth R (F.obj U)
theorem map_sq (hI : I ^ 2 = 0) (B : Type) [CommRing B] [Algebra R B] : I.map (algebraMap R B) ^ 2 = 0 := by
  rw [← Ideal.map_pow, hI, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.zero_eq_bot]
theorem surjective_spMap_sqZero {B B₀ : Type} [CommRing B] [CommRing B₀] (p : B →+* B₀) (hp : Function.Surjective p)
    {J : Ideal B} (hJ : J ^ 2 = 0) (hk : ∀ b, p b = 0 → b ∈ J) : Surjective (spMap p) :=
  ⟨(PrimeSpectrum.isHomeomorph_comap p (fun x ↦ ⟨1, one_pos, by simpa using hp x⟩) fun b hb ↦
    ⟨2, by simpa [hJ] using Ideal.pow_mem_pow (hk b hb) 2⟩).surjective⟩
variable {π : R →+* R₀} {s₀ : X₀ ⟶ Sp R₀}
abbrev Cr (hI : I ^ 2 = 0) (π : R →+* R₀) (s₀ : X₀ ⟶ Sp R₀) : Type 1 := Cris.H1 (divided₂ hI) (s₀ ≫ spMap π)
namespace Sys
variable (S S' : Sys I π s₀) (hI : I ^ 2 = 0)
@[reducible] def thickObj (U : AffOp X₀) : Thick (divided₂ hI) (s₀ ≫ spMap π) where
  B := S.F.obj U
  J := I.map (algebraMap R (S.F.obj U))
  δ := divided₂ (map_sq hI _)
  nil := isDPNilpotent_squareZero _
  dp := isDPMorphism_sqDP hI _ _ fun _ ha ↦ Ideal.mem_map_of_mem _ ha
  B₀ := Sec s₀ U.unop.1
  π := S.p U
  surj := S.surj U
  ker := S.ker U
  x := affPt s₀ U.unop
  w := by
    rw [← Category.assoc, affPt_w, ← Cris.spMap_comp]
    exact congrArg spMap (RingHom.ext fun r ↦ ((S.semi U).map_algebraMap r).symm)
def thickHom {U V : AffOp X₀} (a : U ⟶ V) (α : S.F.obj U →ₐ[R] S'.F.obj V)
    (h : ∀ b, S'.p V (α b) = mp (OAff s₀) a (S.p U b)) : S.thickObj hI U ⟶ S'.thickObj hI V where
  φ := α
  φ₀ := (Sec.res s₀ (leOfHom a.unop) : Sec s₀ U.unop.1 →+* Sec s₀ V.unop.1)
  comm b := (h b).symm
  dp := isDPMorphism_sqDP (map_sq hI _) (map_sq hI _) _ fun b hb ↦ (S'.ker V _).1 (by
    have : S.p U b = 0 := (S.ker U b).2 hb
    exact (h b).trans (by rw [this, map_zero]))
  pt := affPt_res s₀ (leOfHom a.unop)
def thick : AffOp X₀ ⥤ Thick (divided₂ hI) (s₀ ≫ spMap π) where
  obj := S.thickObj hI
  map a := S.thickHom S hI a (mp S.F a) (S.nat a)
  map_id U := Thick.hom_ext (mp_id S.F U)
  map_comp a b := Thick.hom_ext (mp_comp S.F a b)
def coef : CoefMap (RingHom.id R) (O (divided₂ hI) (s₀ ≫ spMap π)) S.F where
  G := S.thick hI
  α U := RingHom.id (S.F.obj U)
  naturality _ _ := rfl
  smul _ _ _ := rfl
def r : Cr hI π s₀ →ₗ[R] CatCoh.H1 S.F := (S.coef hI).pull1
def K : Submodule R (Cr hI π s₀) := LinearMap.ker (S.r hI)
def redO : CoefMap π S.F (OAff s₀) where
  G := 𝟭 _
  α := S.p
  naturality a b := S.nat a b
  smul U := S.semi U
def IsIdealValuedLiftSystemCochain (g : C0 S.F) : Prop := ∀ U, g U ∈ I.map (algebraMap R (S.F.obj U))
def IsIdealValuedLiftSystemCocycle (z : Z1 S.F) : Prop := ∀ (U V : AffOp X₀) (a : U ⟶ V), z.1 U V a ∈ I.map (algebraMap R (S.F.obj V))
structure Presents {X : Scheme.{0}} (s : X ⟶ Sp R) (i : X₀ ⟶ X) where

  y : ∀ U : AffOp X₀, Sp (S.F.obj U) ⟶ X
  isOpen : ∀ U, IsOpenImmersion (y U)
  base : ∀ U, y U ≫ s = spMap (algebraMap R (S.F.obj U))
  nat : ∀ ⦃U V : AffOp X₀⦄ (a : U ⟶ V), spMap (mp S.F a : S.F.obj U →+* S.F.obj V) ≫ y U = y V
  red : ∀ U, spMap (S.p U) ≫ y U = affPt s₀ U.unop ≫ i

  cover : ∀ x : X, ∃ U, x ∈ Set.range (y U).base
theorem cover_of_surjective {X : Scheme.{0}} {i : X₀ ⟶ X} (hi : Surjective i) (y : ∀ U : AffOp X₀, Sp (S.F.obj U) ⟶ X)
    (red : ∀ U, spMap (S.p U) ≫ y U = affPt s₀ U.unop ≫ i) (x : X) : ∃ U, x ∈ Set.range (y U).base := by
  obtain ⟨x₀, rfl⟩ := hi.surj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  have hx' : x₀ ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨q, rfl⟩ := hx'
  refine ⟨Opposite.op ⟨U, hU⟩, spMap (S.p (Opposite.op ⟨U, hU⟩)) q, ?_⟩
  have := congrArg (fun f : Sp (Sec s₀ U) ⟶ X ↦ f q) (red (Opposite.op ⟨U, hU⟩))
  exact this
def Presents.ofSurjective {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X} (hi : Surjective i)
    (y : ∀ U : AffOp X₀, Sp (S.F.obj U) ⟶ X) (isOpen : ∀ U, IsOpenImmersion (y U))
    (base : ∀ U, y U ≫ s = spMap (algebraMap R (S.F.obj U)))
    (nat : ∀ ⦃U V : AffOp X₀⦄ (a : U ⟶ V), spMap (mp S.F a : S.F.obj U →+* S.F.obj V) ≫ y U = y V)
    (red : ∀ U, spMap (S.p U) ≫ y U = affPt s₀ U.unop ≫ i) : S.Presents s i :=
  ⟨y, isOpen, base, nat, red, S.cover_of_surjective hi y red⟩
include hI in

theorem surjective_spMap_p (U : AffOp X₀) : Surjective (spMap (S.p U)) :=
  surjective_spMap_sqZero (S.p U) (S.surj U) (map_sq hI _) fun b hb ↦ (S.ker U b).1 hb
include hI in

theorem Presents.surjective {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X} (P : S.Presents s i) : Surjective i := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, q, rfl⟩ := P.cover x
  obtain ⟨q₀, rfl⟩ := (S.surjective_spMap_p hI U).surj q
  refine ⟨affPt s₀ U.unop q₀, ?_⟩
  have := congrArg (fun f : Sp (Sec s₀ U.unop.1) ⟶ X ↦ f q₀) (P.red U)
  simpa only [Scheme.Hom.comp_apply] using this.symm
structure LocIso where

  φ : ∀ U : AffOp X₀, S.F.obj U ≃ₐ[R] S'.F.obj U
  red : ∀ U b, S'.p U (φ U b) = S.p U b
def Full : Prop := ∀ z : Z1 S.F, S.IsIdealValuedLiftSystemCocycle z → ∃ c ∈ I • (⊤ : Submodule R (Cr hI π s₀)), S.r hI c = H1.mk _ z
end Sys
structure IsTheta (I : Ideal R) {B B₀ B' : Type} [CommRing B] [Algebra R B] [CommRing B₀] [Algebra R₀ B₀] [CommRing B']
    [Algebra R B'] (p : B →+* B₀) (α β : B →ₐ[R] B') (θ : Ω[B₀⁄R₀] →+ B') : Prop where
  smul : ∀ b w, θ (p b • w) = α b * θ w
  der : ∀ b, θ (D R₀ B₀ (p b)) = α b - β b
  mem : ∀ w, θ w ∈ I.map (algebraMap R B')
theorem isTheta_zero (I : Ideal R) {B B₀ B' : Type} [CommRing B] [Algebra R B] [CommRing B₀] [Algebra R₀ B₀]
    [CommRing B'] [Algebra R B'] (p : B →+* B₀) (α : B →ₐ[R] B') : IsTheta (R₀ := R₀) I p α α 0 :=
  ⟨fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
def Sys.LocIso.IsDefect {S S' : Sys I π s₀} (Φ : S.LocIso S')
    (θ : ∀ (U V : AffOp X₀) (_ : U ⟶ V), Ω[Sec s₀ U.unop.1⁄R₀] →+ S'.F.obj V) : Prop :=
  ∀ (U V : AffOp X₀) (a : U ⟶ V), IsTheta I (S.p U) ((mp S'.F a).comp (Φ.φ U : S.F.obj U →ₐ[R] S'.F.obj U))
    ((Φ.φ V : S.F.obj V →ₐ[R] S'.F.obj V).comp (mp S.F a)) (θ U V a)
def Sys.LocIso.refl (S : Sys I π s₀) : S.LocIso S := ⟨fun _ ↦ AlgEquiv.refl, fun _ _ ↦ rfl⟩
theorem redMor (hI : I ^ 2 = 0) (hk : RingHom.ker π = I) (s₀ : X₀ ⟶ Sp R₀) :
    IsMor (divided₂ hI) (s₀ ≫ spMap π) (dp0 R₀) s₀ π (𝟙 X₀) where
  dp := by
    have z : ∀ a ∈ I, π a = 0 := fun a ha ↦ RingHom.mem_ker.1 (hk ▸ ha)
    refine (isDPMorphism_iff _ _ _).2 ⟨Ideal.map_le_iff_le_comap.2 fun a ha ↦ z a ha, fun n hn a ha ↦ ?_⟩
    rw [z a ha, z _ ((divided₂ hI).dpow_mem hn ha), dpow_eval_zero _ hn]
  w := Category.id_comp _
def rho (hI : I ^ 2 = 0) (hk : RingHom.ker π = I) (s₀ : X₀ ⟶ Sp R₀) : Cr hI π s₀ →ₛₗ[π] FirstDeRham s₀ :=
  (redMor hI hk s₀).pull1
def FormOf (hI : I ^ 2 = 0) (hk : RingHom.ker π = I) (c : Cr hI π s₀) (w : GlobForm s₀) : Prop :=
  ∃ f : Form s₀, Form.cl s₀ f = rho hI hk s₀ c ∧ (cmpForm s₀ f).1 = w
def evForm (s₀ : X₀ ⟶ Sp R₀) (U : AffOp X₀) : GlobForm s₀ →ₗ[R₀] Ω[Sec s₀ U.unop.1⁄R₀] where
  toFun w := w.1 U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def Const (s₀ : X₀ ⟶ Sp R₀) : Prop :=
  ∀ g : C0 (OAff s₀), d0 _ g = 0 → ∃ r : R₀, ∀ U, g U = algebraMap R₀ (Sec s₀ U.unop.1) r
def Par (s₀ : X₀ ⟶ Sp R₀) : Prop := ∀ U : AffOp X₀, IsBaseChange (Sec s₀ U.unop.1) (evForm s₀ U)
structure Good (s₀ : X₀ ⟶ Sp R₀) : Prop where
  const : Const s₀
  par : Par s₀
  proj : Module.Projective R₀ (GlobForm s₀)
  surj : ∀ w : GlobForm s₀, ∃ f : Form s₀, (cmpForm s₀ f).1 = w
  inj : ∀ f : Form s₀, Form.cl s₀ f = 0 ↔ cmpForm s₀ f = 0
def RhoBC (hI : I ^ 2 = 0) (hk : RingHom.ker π = I) (s₀ : X₀ ⟶ Sp R₀) : Prop :=
  Function.Surjective (rho hI hk s₀) ∧ ∀ c, rho hI hk s₀ c = 0 ↔ c ∈ I • (⊤ : Submodule R (Cr hI π s₀))
section Self
variable {X : Scheme.{0}} (s : X ⟶ Sp R)
theorem smooth_sec_affine [Smooth s] (U : X.affineOpens) : Algebra.Smooth R (Sec s U.1) := by
  haveI : IsOpenImmersion (affPt s U) := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have h : Smooth (affPt s U ≫ s) := inferInstance
  rw [affPt_w] at h
  exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h)
def Sys.self [Smooth s] : Sys (⊥ : Ideal R) (RingHom.id R) s where
  F := OAff s
  p _ := RingHom.id _
  semi _ := fun _ _ ↦ rfl
  nat _ _ := rfl
  surj _ := Function.surjective_id
  ker U b := by simp [Ideal.map_bot]
  smooth U := smooth_sec_affine s U.unop
def Sys.selfPresents [Smooth s] : (Sys.self s).Presents s (𝟙 X) :=
  Sys.Presents.ofSurjective _ inferInstance (fun U ↦ affPt s U.unop)
    (fun U ↦ IsAffineOpen.isOpenImmersion_fromSpec U.unop.2) (fun U ↦ affPt_w s U.unop)
    (fun _ _ a ↦ affPt_res s (leOfHom a.unop)) fun U ↦ by
      change spMap (RingHom.id _) ≫ affPt s U.unop = affPt s U.unop ≫ 𝟙 X
      rw [Category.comp_id, Cris.spMap_id, Category.id_comp]
example [Smooth s] : (Sys.LocIso.refl (Sys.self s)).IsDefect (fun _ _ _ ↦ 0) := fun _ _ _ ↦ isTheta_zero _ _ _
example [Smooth s] {Y : Scheme.{0}} (t : Y ⟶ Sp R) (i : X ⟶ Y) (hi : ¬ Surjective i) :
    IsEmpty ((Sys.self s).Presents t i) :=
  ⟨fun P ↦ hi (P.surjective _ (by simp))⟩
end Self
end GlobalTheory.LiftSys


