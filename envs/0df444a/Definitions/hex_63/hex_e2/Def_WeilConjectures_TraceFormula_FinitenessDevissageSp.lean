-- Prove2me | Definitions.hex_63.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessDevissageSp
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageSp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:00:09.653765+00:00
-- url     : https://prove2.me/theorems/63e22dce-ff3d-5dee-bc74-5c939675b470
-- title:
--   Specialization maps of finite locally constant sheaves
-- statement:
--   For an étale $f:X'\to S$ and geometric points $s',t'$ of $X'$: `ptX`, `toTop`, `ptE` points of étale neighbourhoods; `liftPtHom` lifts a specialization $t'\rightsquigarrow s'$ over $S$ to $X'$, compatibly with specialization maps (`sp_liftPtHom`). A finite locally constant sheaf is trivialized étale-locally around any geometric point (`exists_lift_trivial`) and has finite stalks (`finiteStalks_of_lcc`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit
import Definitions.hex_8c.hex_24.Def_WeilConjectures_HigherDirectImage_SpBasic
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_ca.hex_44.Def_WeilConjectures_HigherDirectImage_SpLift
import Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh
import Definitions.hex_27.hex_d7.Def_WeilConjectures_HigherDirectImage_SpSection
import Theorems.hex_62.hex_ae.Thm_FamousTheorems_four_lemma_7b

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Specialization maps of finite locally constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {S X' : Scheme.{u}} (f : X' ⟶ S) [AlgebraicGeometry.Etale f]
  {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s' : Spec (.of Ω) ⟶ X'} {t' : Spec (.of Ω') ⟶ X'}
  (α : Scheme.pointSmallEtale (t' ≫ f) ⟶ Scheme.pointSmallEtale (s' ≫ f))

/-- The geometric point `s'` as a point of the étale neighbourhood `X'` of `s' ≫ f`. -/
abbrev ptX : (Scheme.pointSmallEtale (s' ≫ f)).fiber.obj (Scheme.Etale.mk f) :=
  Over.homMk s' rfl

/-- The map from an étale object over `X'`, viewed over `S`, to `X'`. -/
def toTop (V : X'.Etale) : (etaleMap f).obj V ⟶ Scheme.Etale.mk f :=
  MorphismProperty.Over.homMk V.hom rfl trivial

/-- A point of an étale object over `X'` as a point of its image over `S`. -/
abbrev ptE {V : X'.Etale} (x : (Scheme.pointSmallEtale s').fiber.obj V) :
    (Scheme.pointSmallEtale (s' ≫ f)).fiber.obj ((etaleMap f).obj V) :=
  Over.homMk x.left (by
    change x.left ≫ V.hom ≫ f = s' ≫ f
    have h : x.left ≫ V.hom = s' := Over.w x
    rw [← Category.assoc, h])

variable {f α}

lemma ptE_map {V : X'.Etale} (x : (Scheme.pointSmallEtale s').fiber.obj V) :
    (Scheme.pointSmallEtale (s' ≫ f)).fiber.map (toTop f V) (ptE f x) = ptX f := by
  apply Over.OverMorphism.ext
  exact Over.w x

variable (hα : (α.hom.app (Scheme.Etale.mk f) (ptX f)).left = t')

include hα in
lemma liftPtHom_cond {V : X'.Etale} (x : (Scheme.pointSmallEtale s').fiber.obj V) :
    (α.hom.app ((etaleMap f).obj V) (ptE f x)).left ≫ V.hom = t' := by
  have h := ConcreteCategory.congr_hom (α.hom.naturality (toTop f V)) (ptE f x)
  simp only [ConcreteCategory.comp_apply] at h
  rw [ptE_map] at h
  exact (congrArg (fun z ↦ z.left) h).symm.trans hα

/-- Lift to `X'` of a specialization of geometric points of `S`. -/
def liftPtHom : Scheme.pointSmallEtale t' ⟶ Scheme.pointSmallEtale s' :=
  ⟨{ app := fun V ↦ TypeCat.ofHom fun x ↦
        (Over.homMk (α.hom.app ((etaleMap f).obj V) (ptE f x)).left (liftPtHom_cond hα x) :
          (Scheme.pointSmallEtale t').fiber.obj V)
     naturality := fun V W g ↦ by
      ext x
      apply Over.OverMorphism.ext
      have h := ConcreteCategory.congr_hom (α.hom.naturality ((etaleMap f).map g)) (ptE f x)
      simp only [ConcreteCategory.comp_apply] at h
      have e : (Scheme.pointSmallEtale (s' ≫ f)).fiber.map ((etaleMap f).map g) (ptE f x) =
          ptE f ((Scheme.pointSmallEtale s').fiber.map g x) := by
        apply Over.OverMorphism.ext
        rfl
      rw [e] at h
      change (α.hom.app _ (ptE f ((Scheme.pointSmallEtale s').fiber.map g x))).left =
        (α.hom.app _ (ptE f x)).left ≫ g.left
      rw [h]
      rfl }⟩

include hα in
lemma liftPtHom_app_left {V : X'.Etale} (x : (Scheme.pointSmallEtale s').fiber.obj V) :
    ((liftPtHom (f := f) (α := α) hα).hom.app V x).left = (α.hom.app ((etaleMap f).obj V) (ptE f x)).left :=
  rfl

include hα in

lemma liftPtHom_fiberCompEquiv (V : S.Etale) (x : (Scheme.pointSmallEtale (s' ≫ f)).fiber.obj V) :
    (liftPtHom (f := f) (α := α) hα).hom.app ((smallEtaleBaseChange f).obj V)
        (fiberCompEquiv f s' V x) = fiberCompEquiv f t' V (α.hom.app V x) := by
  apply Over.OverMorphism.ext
  rw [liftPtHom_app_left]
  change _ = pullback.lift _ t' _
  apply pullback.hom_ext
  · let cV : (etaleMap f).obj ((smallEtaleBaseChange f).obj V) ⟶ V :=
      (etaleMapAdj f).counit.app V
    have h := ConcreteCategory.congr_hom (α.hom.naturality cV)
      (ptE f ((fiberCompEquiv f s' V) x))
    simp only [ConcreteCategory.comp_apply] at h
    have e : (Scheme.pointSmallEtale (s' ≫ f)).fiber.map cV
        (ptE f ((fiberCompEquiv f s' V) x)) = x := by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    rw [e] at h
    have h2 := congrArg (fun z ↦ z.left) h
    exact h2.symm.trans (pullback.lift_fst _ _ _).symm
  · exact (liftPtHom_cond hα ((fiberCompEquiv f s' V) x)).trans (pullback.lift_snd _ _ _).symm

include hα in

lemma sp_liftPtHom (F : SmallEtaleAbelianSheaf S) :
    (sheafFiberPullbackIso f s').hom.app F ≫ sp (liftPtHom (f := f) (α := α) hα)
        ((smallEtalePullback f).obj F) =
      sp α F ≫ (sheafFiberPullbackIso f t').hom.app F := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ (fun V x ↦ ?_)
  have h1 := toPresheafFiber_sheafFiberPullbackIso_hom f s' F V x
  have h2 := toPresheafFiber_sheafFiberPullbackIso_hom f t' F V (α.hom.app V x)
  have h3 := sp_germ (liftPtHom (f := f) (α := α) hα) ((smallEtalePullback f).obj F)
    ((smallEtaleBaseChange f).obj V) (fiberCompEquiv f s' V x)
  have h4 := sp_germ α F V x
  rw [liftPtHom_fiberCompEquiv] at h3
  calc _ = ((Scheme.pointSmallEtale (s' ≫ f)).toPresheafFiber V x F.obj ≫
        (sheafFiberPullbackIso f s').hom.app F) ≫ sp (liftPtHom (f := f) (α := α) hα)
          ((smallEtalePullback f).obj F) := (Category.assoc _ _ _).symm
    _ = _ := by
      rw [h1, Category.assoc, h3, ← h2, ← Category.assoc]
      exact (congrArg (fun φ ↦ φ ≫ (sheafFiberPullbackIso f t').hom.app F) h4).symm

lemma exists_lift_trivial (F : SmallEtaleAbelianSheaf S) (hF : IsFiniteLocallyConstant F)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    ∃ (X' : Scheme.{u}) (f : X' ⟶ S) (_ : AlgebraicGeometry.Etale f) (A : Ab.{u + 1})
      (_ : Finite (ToType A)) (s' : Spec (.of Ω) ⟶ X'), s' ≫ f = s ∧
        Nonempty ((smallEtalePullback f).obj F ≅
          (constantSheaf (smallEtaleSiteTopology X') Ab.{u + 1}).obj A) := by
  obtain ⟨P⟩ := hF
  obtain ⟨j, y, hy⟩ := P.cover.exists_eq (s default)
  have hj : AlgebraicGeometry.Etale (P.cover.f j) := P.cover.map_prop j
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (P.cover.f j) s y hy
  exact ⟨_, P.cover.f j, hj, P.coefficient j, P.coefficient_finite j, l, hl, ⟨P.pullbackIso j⟩⟩

theorem finiteStalks_of_lcc (F : SmallEtaleAbelianSheaf S) (hF : IsFiniteLocallyConstant F) :
    FiniteStalks F := by
  intro Ω _ _ s
  obtain ⟨X', f, hf, A, hA, s', hs', ⟨e⟩⟩ := exists_lift_trivial F hF s
  subst hs'
  have : IsIso (constGerm s' A) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_constGerm s' A)
  let E : (Scheme.pointSmallEtale (s' ≫ f)).sheafFiber.obj F ≅ A :=
    (sheafFiberPullbackIso f s').app F ≪≫
      (Scheme.pointSmallEtale s').sheafFiber.mapIso e ≪≫ (asIso (constGerm s' A)).symm
  exact Finite.of_equiv _ E.addCommGroupIsoToAddEquiv.symm.toEquiv

section Four

variable {A B C D A' B' C' D' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [AddCommGroup D']
  {a : A →+ B} {b : B →+ C} {c : C →+ D} {a' : A' →+ B'} {b' : B' →+ C'} {c' : C' →+ D'}
  {φA : A →+ A'} {φB : B →+ B'} {φC : C →+ C'} {φD : D →+ D'}

lemma surjective_four (hbc : Function.Exact b c) (hab' : Function.Exact a' b')
    (hbc' : Function.Exact b' c')
    (ca : ∀ x, φB (a x) = a' (φA x)) (cb : ∀ x, φC (b x) = b' (φB x))
    (cc : ∀ x, φD (c x) = c' (φC x))
    (hA : Function.Surjective φA) (hC : Function.Surjective φC) (hD : Function.Injective φD) :
    Function.Surjective φB :=
  FamousTheorems.four_lemma_7b (R := ℤ) a.toIntLinearMap b.toIntLinearMap c.toIntLinearMap
    a'.toIntLinearMap b'.toIntLinearMap c'.toIntLinearMap φA.toIntLinearMap φB.toIntLinearMap
    φC.toIntLinearMap φD.toIntLinearMap (LinearMap.ext fun x ↦ (ca x).symm)
    (LinearMap.ext fun x ↦ (cb x).symm) (LinearMap.ext fun x ↦ (cc x).symm) hbc hab' hbc' hA hC hD

lemma injective_four (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hab' : Function.Exact a' b')
    (ca : ∀ x, φB (a x) = a' (φA x)) (cb : ∀ x, φC (b x) = b' (φB x))
    (cc : ∀ x, φD (c x) = c' (φC x))
    (hA : Function.Surjective φA) (hB : Function.Injective φB) (hD : Function.Injective φD) :
    Function.Injective φC := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : c z = 0 := hD (by rw [cc, hz, map_zero, map_zero])
  obtain ⟨x, rfl⟩ := (hbc z).1 h1
  have h2 : b' (φB x) = 0 := by rw [← cb, hz]
  obtain ⟨w, hw⟩ := (hab' _).1 h2
  obtain ⟨v, rfl⟩ := hA w
  have : x = a v := hB (by rw [ca, hw])
  rw [this, hab.apply_apply_eq_zero]

lemma finite_of_exact (hab : Function.Exact a b) [Finite A] [Finite C] : Finite B := by
  let σ : Set.range b → B := fun z ↦ z.2.choose
  have hσ : ∀ z, b (σ z) = z := fun z ↦ z.2.choose_spec
  refine Finite.of_surjective (fun p : Set.range b × A ↦ σ p.1 + a p.2) (fun y ↦ ?_)
  have h : b (y - σ ⟨b y, y, rfl⟩) = 0 := by rw [map_sub, hσ, sub_self]
  obtain ⟨v, hv⟩ := (hab _).1 h
  exact ⟨(⟨b y, y, rfl⟩, v), by simp only [hv, add_sub_cancel]⟩

end Four

section SheafFour

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  (β : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  {A B C D : SmallEtaleAbelianSheaf S} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D}

lemma exact_fiber {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (hab : a ≫ b = 0)
    (h : (ShortComplex.mk a b hab).Exact) :
    Function.Exact ((Scheme.pointSmallEtale s).sheafFiber.map a).hom
      ((Scheme.pointSmallEtale s).sheafFiber.map b).hom :=
  (ShortComplex.ab_exact_iff_function_exact _).1 (h.map (Scheme.pointSmallEtale s).sheafFiber)

lemma sp_naturality_apply {F G : SmallEtaleAbelianSheaf S} (g : F ⟶ G) (x) :
    sp β G (((Scheme.pointSmallEtale s).sheafFiber.map g).hom x) =
      ((Scheme.pointSmallEtale t).sheafFiber.map g).hom (sp β F x) :=
  (ConcreteCategory.comp_apply _ _ x).symm.trans
    ((ConcreteCategory.congr_hom ((GrothendieckTopology.Point.Hom.sheafFiber
      (A := Ab.{u + 1}) β).naturality g) x).trans (ConcreteCategory.comp_apply _ _ x))

theorem sp_surjective_four (hab : a ≫ b = 0) (hbc : b ≫ c = 0)
    (h₁ : (ShortComplex.mk a b hab).Exact) (h₂ : (ShortComplex.mk b c hbc).Exact)
    (hA : Function.Surjective (sp β A)) (hC : Function.Surjective (sp β C))
    (hD : Function.Injective (sp β D)) : Function.Surjective (sp β B) :=
  surjective_four (exact_fiber s hbc h₂) (exact_fiber t hab h₁) (exact_fiber t hbc h₂)
    (sp_naturality_apply β a)
    (sp_naturality_apply β b) (sp_naturality_apply β c) hA hC hD

theorem sp_injective_four (hab : a ≫ b = 0) (hbc : b ≫ c = 0)
    (h₁ : (ShortComplex.mk a b hab).Exact) (h₂ : (ShortComplex.mk b c hbc).Exact)
    (hA : Function.Surjective (sp β A)) (hB : Function.Injective (sp β B))
    (hD : Function.Injective (sp β D)) : Function.Injective (sp β C) :=
  injective_four (exact_fiber s hab h₁) (exact_fiber s hbc h₂) (exact_fiber t hab h₁)
    (sp_naturality_apply β a) (sp_naturality_apply β b) (sp_naturality_apply β c) hA hB hD

theorem finiteStalks_of_exact (hab : a ≫ b = 0) (h : (ShortComplex.mk a b hab).Exact)
    (hA : FiniteStalks A) (hC : FiniteStalks C) : FiniteStalks B := by
  intro Ω _ _ s
  have := hA Ω s
  have := hC Ω s
  exact finite_of_exact (exact_fiber s hab h)

end SheafFour

end WeilConjectures.TraceFormula.Finiteness


