-- Prove2me | Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
-- name    : WeilConjectures_PoincareDuality_AcycLocal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:31:21.422691+00:00
-- url     : https://prove2.me/theorems/6d25e001-565d-5b69-851f-03fa0f6da2ab
-- title:
--   Local acyclicity at a geometric point
-- statement:
--   Here $f:Y\to\operatorname{Spec}A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ and $a$ a geometric point of $Y$; `fib t g` is the fibre $Y\times_{\operatorname{Spec}A}\operatorname{Spec}K$ of $g$ over $t$.
--   - `EtNbhd a`: étale neighbourhoods of $a$; `DiesLocally v`: every class in $H^v$ of the fibre of a neighbourhood dies on a smaller neighbourhood; `ConstLocally`: classes in $H^0$ become constant; `ClopensDieLocally`, `IdemDiesLocally`: the same for clopen subsets and idempotents.
--   - `milnorRing`: the colimit over neighbourhoods of the global functions of the fibres; `MilnorConnected`: it has no nontrivial idempotent; it is the pushout of $\mathcal O^{sh}_a$ and $K$ over $A$.
--   - `HasFiniteTypeModel A`, `piA1 A`: $\mathbb A^1_A\to\operatorname{Spec}A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local acyclicity at a geometric point -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

section Fibres

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

/-- The fibre of `g` over `t`. -/
abbrev fib {Y : Scheme.{0}} (g : Y ⟶ Spec (.of A)) : Scheme.{0} := pullback g t

/-- The map of fibres induced by `h`. -/
def fibMap {Y Y' : Scheme.{0}} (g : Y ⟶ Spec (.of A)) (h : Y' ⟶ Y) : fib t (h ≫ g) ⟶ fib t g :=
  pullback.map (h ≫ g) t g t h (𝟙 _) (𝟙 _) (by simp) (by simp)

end Fibres

/-- An étale neighbourhood of the geometric point `a`. -/
structure EtNbhd {X : Scheme.{0}} {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X) where

  U : Scheme.{0}

  u : U ⟶ X
  etale : AlgebraicGeometry.Etale u

  l : Spec (.of Ω) ⟶ U
  fac : l ≫ u = a

attribute [instance] EtNbhd.etale

section Local

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)
  (Λ : Ab.{1})

/-- Every class in `H^v` of the fibre of a neighbourhood dies on a smaller neighbourhood. -/
def DiesLocally (v : ℕ) : Prop :=
  ∀ (N : EtNbhd a) (x : SmallEtaleCohomology (fib t (N.u ≫ f)) (const _ Λ) v),
    ∃ (U' : Scheme.{0}) (w : U' ⟶ N.U) (_ : AlgebraicGeometry.Etale w)
      (l' : Spec (.of Ω) ⟶ U') (_ : l' ≫ w = N.l),
      pullbackH (fibMap t (N.u ≫ f) w) Λ v x = 0

/-- Every class in `H⁰` of the fibre of a neighbourhood becomes constant on a smaller neighbourhood. -/
def ConstLocally : Prop :=
  ∀ (N : EtNbhd a) (x : SmallEtaleCohomology (fib t (N.u ≫ f)) (const _ Λ) 0),
    ∃ (U' : Scheme.{0}) (w : U' ⟶ N.U) (_ : AlgebraicGeometry.Etale w)
      (l' : Spec (.of Ω) ⟶ U') (_ : l' ≫ w = N.l)
      (c : SmallEtaleCohomology (Spec (.of K)) (const _ Λ) 0),
      pullbackH (fibMap t (N.u ≫ f) w) Λ 0 x =
        pullbackH (pullback.snd (w ≫ N.u ≫ f) t) Λ 0 c

/-- Every finite family of clopen subsets of the fibre of a neighbourhood becomes trivial on a smaller neighbourhood. -/
def ClopensDieLocally : Prop :=
  ∀ (N : EtNbhd a) (n : ℕ) (C : Fin n → Set (fib t (N.u ≫ f))),
    (∀ i, IsClopen (C i)) →
    ∃ (U' : Scheme.{0}) (w : U' ⟶ N.U) (_ : AlgebraicGeometry.Etale w)
      (l' : Spec (.of Ω) ⟶ U') (_ : l' ≫ w = N.l),
      ∀ i, (fibMap t (N.u ≫ f) w) ⁻¹' C i = ∅ ∨ (fibMap t (N.u ≫ f) w) ⁻¹' C i = Set.univ

end Local

section Clopen

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

/-- The map of fibres induced by a morphism over `Spec A`. -/
def fibMap' {U U'' : Scheme.{0}} (g : U ⟶ Spec (.of A)) (g'' : U'' ⟶ Spec (.of A))
    (w : U'' ⟶ U) (h : g'' = w ≫ g) : fib t g'' ⟶ fib t g :=
  pullback.map g'' t g t w (𝟙 _) (𝟙 _) (by rw [h]; simp) (by simp)

lemma fibMap'_comp {U U₁ U₂ : Scheme.{0}} (g : U ⟶ Spec (.of A)) (g₁ : U₁ ⟶ Spec (.of A))
    (g₂ : U₂ ⟶ Spec (.of A)) (w : U₁ ⟶ U) (w₁ : U₂ ⟶ U₁) (h : g₁ = w ≫ g) (h₁ : g₂ = w₁ ≫ g₁) :
    fibMap' t g₁ g₂ w₁ h₁ ≫ fibMap' t g g₁ w h =
      fibMap' t g g₂ (w₁ ≫ w) (by rw [h₁, h, Category.assoc]) := by
  apply pullback.hom_ext
  · simp only [fibMap', pullback.map, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    simp
  · simp only [fibMap', pullback.map, Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

/-- Every finite family of idempotents of the fibre of an affine neighbourhood becomes trivial on a smaller neighbourhood. -/
def IdemDiesLocally : Prop :=
  ∀ (N : EtNbhd a), IsAffine N.U → ∀ (n : ℕ) (e : Fin n → Γ(fib t (N.u ≫ f), ⊤)),
    (∀ i, IsIdempotentElem (e i)) →
    ∃ (U' : Scheme.{0}) (w : U' ⟶ N.U) (_ : AlgebraicGeometry.Etale w)
      (l' : Spec (.of Ω) ⟶ U') (_ : l' ≫ w = N.l),
      ∀ i, (fibMap t (N.u ≫ f) w).appTop (e i) = 0 ∨ (fibMap t (N.u ≫ f) w).appTop (e i) = 1

end Clopen

section Milnor

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

lemma fibMap'_id {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) (h : g = 𝟙 U ≫ g) :
    fibMap' t g g (𝟙 U) h = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [fibMap', pullback.map, Category.id_comp]
    erw [pullback.lift_fst]
    simp
  · simp only [fibMap', pullback.map, Category.id_comp]
    erw [pullback.lift_snd]
    simp

lemma fibMap'_comp_appTop {U U₁ U₂ : Scheme.{0}} (g : U ⟶ Spec (.of A))
    (g₁ : U₁ ⟶ Spec (.of A)) (g₂ : U₂ ⟶ Spec (.of A)) (w : U₁ ⟶ U) (w₁ : U₂ ⟶ U₁)
    (h : g₁ = w ≫ g) (h₁ : g₂ = w₁ ≫ g₁) (h₂ : g₂ = (w₁ ≫ w) ≫ g) :
    (fibMap' t g g₂ (w₁ ≫ w) h₂).appTop =
      (fibMap' t g g₁ w h).appTop ≫ (fibMap' t g₁ g₂ w₁ h₁).appTop := by
  rw [← fibMap'_comp t g g₁ g₂ w w₁ h h₁, Scheme.Hom.comp_appTop]

variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Y)

lemma nbhd_w {V W : Nbhd a} (b : W ⟶ V) : W.1.hom = b.1.left ≫ V.1.hom :=
  (Over.w b.1.toCommaMorphism).symm

lemma nbhd_wf {V W : Nbhd a} (b : W ⟶ V) : W.1.hom ≫ f = b.1.left ≫ V.1.hom ≫ f := by
  rw [nbhd_w a b, Category.assoc]

/-- Global functions on the fibres of the étale neighbourhoods of `a`. -/
def milnorDiagram : (Nbhd a)ᵒᵖ ⥤ CommRingCat.{0} where
  obj V := Γ(fib t (V.unop.1.hom ≫ f), ⊤)
  map {V W} b := (fibMap' t (V.unop.1.hom ≫ f) (W.unop.1.hom ≫ f) b.unop.1.left
    (nbhd_wf f a b.unop)).appTop
  map_id V := by
    change (fibMap' t _ _ (𝟙 _) _).appTop = _
    exact (congrArg Scheme.Hom.appTop (fibMap'_id t _ _)).trans Scheme.Hom.id_appTop
  map_comp b c := by
    change (fibMap' t _ _ (c.unop.1.left ≫ b.unop.1.left) _).appTop = _
    exact fibMap'_comp_appTop t _ _ _ _ _ (nbhd_wf f a b.unop) (nbhd_wf f a c.unop) _

/-- The colimit of `milnorDiagram`. -/
abbrev milnorRing : CommRingCat.{0} := colimit (milnorDiagram t f a)

/-- `milnorRing` has no idempotent other than 0 and 1. -/
def MilnorConnected : Prop :=
  ∀ m : milnorRing t f a, IsIdempotentElem m → m = 0 ∨ m = 1

/-- The identity étale neighbourhood of `a`. -/
def nbhdId : Nbhd a := ⟨Scheme.Etale.mk (𝟙 Y), Over.homMk a (Category.comp_id a)⟩

lemma fibMap'_fst {U U'' : Scheme.{0}} (g : U ⟶ Spec (.of A)) (g'' : U'' ⟶ Spec (.of A))
    (w : U'' ⟶ U) (h : g'' = w ≫ g) :
    fibMap' t g g'' w h ≫ pullback.fst g t = pullback.fst g'' t ≫ w := by
  simp only [fibMap', pullback.map]
  erw [pullback.lift_fst]

/-- The map from `A` to the strict henselization at `a`. -/
def baseA : CommRingCat.of A ⟶ OSh a :=
  (Scheme.ΓSpecIso (.of A)).inv ≫ ((nbhdId a).1.hom ≫ f).appTop ≫
    colimit.ι (shDiagram a) (Opposite.op (nbhdId a))

/-- The map `A ⟶ K` given by `t`. -/
def baseK : CommRingCat.of A ⟶ CommRingCat.of K :=
  (Scheme.ΓSpecIso (.of A)).inv ≫ t.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom

set_option backward.isDefEq.respectTransparency false in

/-- The map from the strict henselization at `a` to `milnorRing`. -/
def oshToMilnor : OSh a ⟶ milnorRing t f a :=
  colimit.desc (shDiagram a)
    { pt := milnorRing t f a
      ι :=
        { app V := (pullback.fst (V.unop.1.hom ≫ f) t).appTop ≫
            colimit.ι (milnorDiagram t f a) V
          naturality {V W} b := by
            refine Eq.trans ?_ (Category.comp_id _).symm
            rw [← colimit.w (milnorDiagram t f a) b]
            change b.unop.1.left.appTop ≫ _ ≫ _ = _ ≫ (fibMap' t _ _ _ _).appTop ≫ _
            rw [← Category.assoc, ← Category.assoc, ← Scheme.Hom.comp_appTop,
              ← Scheme.Hom.comp_appTop, fibMap'_fst] } }

/-- The map from `K` to `milnorRing`. -/
def kToMilnor : CommRingCat.of K ⟶ milnorRing t f a :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd ((nbhdId a).1.hom ≫ f) t).appTop ≫
    colimit.ι (milnorDiagram t f a) (Opposite.op (nbhdId a))

set_option backward.isDefEq.respectTransparency false in
lemma milnor_comm : baseA f a ≫ oshToMilnor t f a = baseK t ≫ kToMilnor t f a := by
  simp only [baseA, baseK, kToMilnor, oshToMilnor, Category.assoc, Iso.hom_inv_id_assoc,
    colimit.ι_desc]
  try congr 1
  try change ((nbhdId a).1.hom ≫ f).appTop ≫ (pullback.fst ((nbhdId a).1.hom ≫ f) t).appTop ≫ _ =
    t.appTop ≫ (pullback.snd ((nbhdId a).1.hom ≫ f) t).appTop ≫ _
  try rw [← Category.assoc, ← Category.assoc, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
    pullback.condition]

section PushoutProof

set_option backward.isDefEq.respectTransparency false

/-- The morphism from an étale neighbourhood to the identity neighbourhood. -/
def toNbhdId (V : Nbhd a) : V ⟶ nbhdId a :=
  ⟨MorphismProperty.Over.homMk V.1.hom (Category.comp_id _), by
    apply Over.OverMorphism.ext
    first
      | exact Over.w V.2
      | (change V.2.left ≫ V.1.hom = a; exact Over.w V.2)
      | simpa using Over.w V.2⟩

lemma fibMap'_snd {U U'' : Scheme.{0}} (g : U ⟶ Spec (.of A)) (g'' : U'' ⟶ Spec (.of A))
    (w : U'' ⟶ U) (h : g'' = w ≫ g) :
    fibMap' t g g'' w h ≫ pullback.snd g t = pullback.snd g'' t := by
  simp only [fibMap', pullback.map]
  erw [pullback.lift_snd]
  exact Category.comp_id _

lemma fst_fibMap'_appTop {U U'' : Scheme.{0}} (g : U ⟶ Spec (.of A))
    (g'' : U'' ⟶ Spec (.of A)) (w : U'' ⟶ U) (h : g'' = w ≫ g) :
    (pullback.fst g t).appTop ≫ (fibMap' t g g'' w h).appTop =
      w.appTop ≫ (pullback.fst g'' t).appTop := by
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, fibMap'_fst]

lemma snd_fibMap'_appTop {U U'' : Scheme.{0}} (g : U ⟶ Spec (.of A))
    (g'' : U'' ⟶ Spec (.of A)) (w : U'' ⟶ U) (h : g'' = w ≫ g) :
    (pullback.snd g t).appTop ≫ (fibMap' t g g'' w h).appTop = (pullback.snd g'' t).appTop := by
  rw [← Scheme.Hom.comp_appTop, fibMap'_snd]

lemma sh_ι_base (V : Nbhd a) :
    (V.1.hom ≫ f).appTop ≫ colimit.ι (shDiagram a) (Opposite.op V) =
      ((nbhdId a).1.hom ≫ f).appTop ≫ colimit.ι (shDiagram a) (Opposite.op (nbhdId a)) := by
  rw [nbhd_wf f a (toNbhdId a V), Scheme.Hom.comp_appTop, Category.assoc,
    ← colimit.w (shDiagram a) (toNbhdId a V).op]
  rfl

lemma milnor_ι_snd (V : Nbhd a) :
    (pullback.snd (V.1.hom ≫ f) t).appTop ≫ colimit.ι (milnorDiagram t f a) (Opposite.op V) =
      (pullback.snd ((nbhdId a).1.hom ≫ f) t).appTop ≫
        colimit.ι (milnorDiagram t f a) (Opposite.op (nbhdId a)) := by
  rw [← colimit.w (milnorDiagram t f a) (toNbhdId a V).op]
  change _ = _ ≫ (fibMap' t _ _ _ _).appTop ≫ _
  rw [← Category.assoc, snd_fibMap'_appTop]

lemma ι_oshToMilnor (V : (Nbhd a)ᵒᵖ) :
    colimit.ι (shDiagram a) V ≫ oshToMilnor t f a =
      (pullback.fst (V.unop.1.hom ≫ f) t).appTop ≫ colimit.ι (milnorDiagram t f a) V :=
  colimit.ι_desc _ _

/-- The affine étale neighbourhoods. -/
def affNbhd : ObjectProperty (Nbhd a)ᵒᵖ := fun V ↦ IsAffine V.unop.1.left

/-- Affine étale neighbourhoods are final. Registered as an instance. -/
instance instFinalFullSubcategoryOppositeNbhdAffNbhdiota : (affNbhd a).ι.Final :=
  Functor.final_of_exists_of_isFiltered_of_fullyFaithful _ fun V ↦ by
    obtain ⟨R, g, _, ψ, h, ⟨b⟩⟩ := exists_specNbhd a V.unop
    exact ⟨⟨Opposite.op (specNbhd a R g ψ h), (inferInstance : IsAffine (Spec R))⟩, ⟨b.op⟩⟩

/-- A colimit over neighbourhoods is computed on affine neighbourhoods. -/
def isColimitAff (G : (Nbhd a)ᵒᵖ ⥤ CommRingCat.{0}) :
    IsColimit ((colimit.cocone G).whisker (affNbhd a).ι) :=
  (Functor.Final.isColimitWhiskerEquiv (affNbhd a).ι (colimit.cocone G)).symm
    (colimit.isColimit G)

lemma stage_isPushout (V : Nbhd a) (hV : IsAffine V.1.left) :
    IsPushout (V.1.hom ≫ f).appTop t.appTop (pullback.fst (V.1.hom ≫ f) t).appTop
      (pullback.snd (V.1.hom ≫ f) t).appTop := by
  have : IsAffine ((𝟭 Scheme).obj V.1.left) := hV
  exact isPushout_appTop_of_isPullback (IsPullback.of_hasPullback _ _)

variable {t f a} in
lemma stage_compat (s : PushoutCocone (baseA f a) (baseK t)) (V : Nbhd a) :
    (V.1.hom ≫ f).appTop ≫ colimit.ι (shDiagram a) (Opposite.op V) ≫ s.inl =
      t.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom ≫ s.inr := by
  rw [← Category.assoc, sh_ι_base, Category.assoc]
  have hc := s.condition
  simp only [baseA, baseK, Category.assoc] at hc
  exact (cancel_epi _).1 hc

/-- The map from a stage of `milnorDiagram` to a pushout cocone. -/
def stageDesc (s : PushoutCocone (baseA f a) (baseK t)) (V : Nbhd a) (hV : IsAffine V.1.left) :
    (milnorDiagram t f a).obj (Opposite.op V) ⟶ s.pt :=
  (stage_isPushout t f a V hV).desc (colimit.ι (shDiagram a) (Opposite.op V) ≫ s.inl)
    ((Scheme.ΓSpecIso (.of K)).hom ≫ s.inr) (stage_compat s V)

/-- The cocone over affine neighbourhoods induced by a pushout cocone. -/
def stageCocone (s : PushoutCocone (baseA f a) (baseK t)) :
    Cocone ((affNbhd a).ι ⋙ milnorDiagram t f a) where
  pt := s.pt
  ι :=
    { app j := stageDesc t f a s j.obj.unop j.property
      naturality j j' b := by
        refine Eq.trans ?_ (Category.comp_id _).symm
        apply (stage_isPushout t f a j.obj.unop j.property).hom_ext
        · change (pullback.fst _ t).appTop ≫ (fibMap' t _ _ _ _).appTop ≫ _ = _
          rw [← Category.assoc, fst_fibMap'_appTop, Category.assoc, stageDesc, stageDesc,
            IsPushout.inl_desc, IsPushout.inl_desc, ← Category.assoc]
          congr 1
          exact colimit.w (shDiagram a) ((affNbhd a).ι.map b)
        · change (pullback.snd _ t).appTop ≫ (fibMap' t _ _ _ _).appTop ≫ _ = _
          rw [← Category.assoc, snd_fibMap'_appTop, stageDesc, stageDesc,
            IsPushout.inr_desc, IsPushout.inr_desc] }

/-- The map from `milnorRing` to a pushout cocone. -/
def milnorDesc (s : PushoutCocone (baseA f a) (baseK t)) : milnorRing t f a ⟶ s.pt :=
  (isColimitAff a (milnorDiagram t f a)).desc (stageCocone t f a s)

lemma ι_milnorDesc (s : PushoutCocone (baseA f a) (baseK t))
    (j : (affNbhd a).FullSubcategory) :
    colimit.ι (milnorDiagram t f a) j.obj ≫ milnorDesc t f a s =
      stageDesc t f a s j.obj.unop j.property :=
  (isColimitAff a (milnorDiagram t f a)).fac (stageCocone t f a s) j

end PushoutProof

end Milnor

/-- `A` is a strict henselization of a scheme locally of finite type over a perfect field. -/
def HasFiniteTypeModel (A : Type) [CommRing A] : Prop :=
  ∃ (S₀ : Scheme.{0}) (k : Type) (_ : Field k) (_ : PerfectField k) (σ : S₀ ⟶ Spec (.of k))
    (_ : LocallyOfFiniteType σ) (Ω : Type) (_ : Field Ω) (_ : IsSepClosed Ω)
    (s : Spec (.of Ω) ⟶ S₀), Nonempty (OSh s ≃+* A)

/-- The projection `𝔸¹_A ⟶ Spec A`. -/
abbrev piA1 (A : Type) [CommRing A] : Spec (.of (Polynomial A)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))

section Kummer

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

end Kummer

end WeilConjectures.PoincareDuality.AcycLocal


