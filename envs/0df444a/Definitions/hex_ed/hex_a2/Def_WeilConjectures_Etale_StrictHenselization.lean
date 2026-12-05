-- Prove2me | Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
-- name    : WeilConjectures_Etale_StrictHenselization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:00:13.022228+00:00
-- url     : https://prove2.me/theorems/eda2cb3b-6702-5301-8bfa-21ee5b459a25
-- title:
--   The strict henselization at a geometric point
-- statement:
--   Let $S$ be a scheme and $s\colon\operatorname{Spec}\Omega\to S$ a morphism from the spectrum of a separably closed field. The étale neighbourhoods of $s$ form a cofiltered, essentially small category.
--
--   - The **strict henselization** is $\mathcal O^{\mathrm{sh}}_{S,s}=\varinjlim_{(V,l)}\Gamma(V,\mathcal O_V)$ over étale neighbourhoods, with the evaluation map $\varphi\colon\mathcal O^{\mathrm{sh}}_{S,s}\to\Omega$.
--   - An affine étale neighbourhood $(\operatorname{Spec}R,\psi\colon R\to\Omega)$ gives a ring map $R\to\mathcal O^{\mathrm{sh}}_{S,s}$ compatible with $\varphi$ and with étale extensions of $R$; every element of $\mathcal O^{\mathrm{sh}}_{S,s}$ comes from such an $R$.
--   - An element is a unit if and only if its image in $\Omega$ is nonzero. Hence $\mathcal O^{\mathrm{sh}}_{S,s}$ is a local ring with maximal ideal $\ker\varphi$.
--   - A monic polynomial over $\mathcal O^{\mathrm{sh}}_{S,s}$ with a simple root $b$ in $\Omega$ (through $\varphi$) has a root lifting $b$. Hence $\mathcal O^{\mathrm{sh}}_{S,s}$ is a henselian local ring, and its residue field is separably closed.
--
--   The field $\Omega$ is only assumed separably closed, and need not be algebraic over the residue field of the image point.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), p. 45, and Lemma 33.3 (tag 04HY), p. 46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The strict henselization at a geometric point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- The category of étale neighbourhoods of a geometric point: the elements of the fibre functor of the corresponding point of the small étale site. -/
abbrev Nbhd : Type (u + 1) := (Scheme.pointSmallEtale s).fiber.Elements

instance Nbhd.instIsCofiltered : IsCofiltered (Nbhd s) :=
  inferInstanceAs (IsCofiltered (Scheme.Etale.forget S ⋙ coyoneda.obj (op (Over.mk s))).Elements)

instance Nbhd.instInitiallySmall : InitiallySmall.{u} (Nbhd s) := (Scheme.pointSmallEtale s).initiallySmall

/-- The diagram of rings of global functions on the étale neighbourhoods of a geometric point. -/
def shDiagram : (Nbhd s)ᵒᵖ ⥤ CommRingCat.{u} where
  obj V := Γ(V.unop.1.left, ⊤)
  map a := a.unop.1.left.appTop
  map_id V := by
    change Scheme.Hom.appTop (𝟙 V.unop.1.left) = _
    exact Scheme.Hom.id_appTop
  map_comp a b := by
    change Scheme.Hom.appTop (b.unop.1.left ≫ a.unop.1.left) = _
    exact Scheme.Hom.comp_appTop _ _

instance hasColimitsOfShape_op_nbhd : HasColimitsOfShape (Nbhd s)ᵒᵖ CommRingCat.{u} :=
  hasColimitsOfShape_of_finallySmall.{u} _ _

instance preservesColimitsOfShape_op_nbhd_forget : PreservesColimitsOfShape (Nbhd s)ᵒᵖ (forget CommRingCat.{u}) :=
  FinallySmall.preservesColimitsOfShape_of_isFiltered.{u} _ _

/-- The strict henselization at a geometric point: the colimit of the rings of global functions on its étale neighbourhoods. -/
abbrev OSh : CommRingCat.{u} := colimit (shDiagram s)

/-- Evaluation at the geometric point, from the global functions of an étale neighbourhood to the field. -/
def evalAt (V : Nbhd s) : (shDiagram s).obj (op V) ⟶ CommRingCat.of Ω :=
  V.2.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom

omit [IsSepClosed Ω] in
lemma appTop_comp_assoc {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {T : CommRingCat.{u}}
    (e : Γ(X, ⊤) ⟶ T) : g.appTop ≫ f.appTop ≫ e = (f ≫ g).appTop ≫ e := by
  rw [Scheme.Hom.comp_appTop, Category.assoc]

lemma evalAt_naturality {V W : Nbhd s} (a : W ⟶ V) :
    (shDiagram s).map a.op ≫ evalAt s W = evalAt s V := by
  have h : W.2.left ≫ a.1.left = V.2.left := congrArg (fun x ↦ Over.Hom.left x) a.2
  exact (appTop_comp_assoc W.2.left a.1.left _).trans
    (congrArg (fun t ↦ Scheme.Hom.appTop t ≫ (Scheme.ΓSpecIso (.of Ω)).hom) h)

/-- The evaluation map from the strict henselization to the separably closed field. -/
def shToΩ : OSh s ⟶ CommRingCat.of Ω :=
  colimit.desc (shDiagram s)
    { pt := CommRingCat.of Ω
      ι :=
        { app := fun V ↦ evalAt s V.unop
          naturality := fun _ _ a ↦ (evalAt_naturality s a.unop).trans
            (Category.comp_id _).symm } }

@[simp]
lemma ι_shToΩ (V : Nbhd s) : colimit.ι (shDiagram s) (op V) ≫ shToΩ s = evalAt s V :=
  colimit.ι_desc _ _

/-- The étale neighbourhood of the geometric point given by an affine étale scheme and a lift of the point. -/
def specNbhd (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : Nbhd s :=
  ⟨Scheme.Etale.mk g, Over.homMk (Spec.map ψ) h⟩

/-- The ring map from the ring of an affine étale neighbourhood to the strict henselization. -/
def ιR (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : R ⟶ OSh s :=
  (Scheme.ΓSpecIso R).inv ≫ colimit.ι (shDiagram s) (op (specNbhd s R g ψ h))

lemma ιR_shToΩ (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : ιR s R g ψ h ≫ shToΩ s = ψ := by
  rw [ιR, Category.assoc]
  erw [ι_shToΩ]
  rw [evalAt]
  change (Scheme.ΓSpecIso R).inv ≫ (Spec.map ψ).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = ψ
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

lemma ιR_etaleExt (R T : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) (τ : R ⟶ T) [Etale (Spec.map τ)] (ψ' : T ⟶ CommRingCat.of Ω)
    (hτ : τ ≫ ψ' = ψ) :
    ∃ h' : Spec.map ψ' ≫ Spec.map τ ≫ g = s, τ ≫ ιR s T (Spec.map τ ≫ g) ψ' h' = ιR s R g ψ h := by
  have h' : Spec.map ψ' ≫ Spec.map τ ≫ g = s := by
    rw [← Category.assoc, ← Spec.map_comp, hτ, h]
  refine ⟨h', ?_⟩
  let a : specNbhd s T (Spec.map τ ≫ g) ψ' h' ⟶ specNbhd s R g ψ h :=
    ⟨MorphismProperty.Over.homMk (Spec.map τ) rfl, by
      refine Over.OverMorphism.ext ?_
      change Spec.map ψ' ≫ Spec.map τ = Spec.map ψ
      rw [← Spec.map_comp, hτ]⟩
  have hw := colimit.w (shDiagram s) a.op
  rw [ιR, ιR, ← hw]
  change τ ≫ (Scheme.ΓSpecIso T).inv ≫ _ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map τ).appTop ≫ _
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (Scheme.ΓSpecIso T).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

lemma exists_specNbhd (V : Nbhd s) :
    ∃ (R : CommRingCat.{u}) (g : Spec R ⟶ S) (_ : Etale g) (ψ : R ⟶ CommRingCat.of Ω)
      (h : Spec.map ψ ≫ g = s), Nonempty (specNbhd s R g ψ h ⟶ V) := by
  obtain ⟨W, x⟩ := V
  obtain ⟨y, hy, rfl⟩ := Over.homMk_surjective x
  dsimp at y hy
  have : Etale W.hom := W.prop
  obtain ⟨R, j, _, ⟨y₀, hy₀⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := y.base default) (U := ⊤) trivial
  have hr : Set.range y.base ⊆ Set.range j.base := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a default]
    exact ⟨y₀, hy₀⟩
  let y' : Spec (.of Ω) ⟶ Spec R := IsOpenImmersion.lift j y hr
  have hy' : y' ≫ j = y := IsOpenImmersion.lift_fac j y hr
  have hψ : Spec.map (Spec.preimage y') ≫ j ≫ W.hom = s := by
    rw [Spec.map_preimage, ← Category.assoc, hy']
    exact hy
  refine ⟨R, j ≫ W.hom, inferInstance, Spec.preimage y', hψ,
    ⟨⟨MorphismProperty.Over.homMk j rfl, ?_⟩⟩⟩
  refine Over.OverMorphism.ext ?_
  change Spec.map (Spec.preimage y') ≫ j = y
  rw [Spec.map_preimage, hy']

lemma exists_ιR (x : OSh s) :
    ∃ (R : CommRingCat.{u}) (g : Spec R ⟶ S) (_ : Etale g) (ψ : R ⟶ CommRingCat.of Ω)
      (h : Spec.map ψ ≫ g = s) (r : R), ιR s R g ψ h r = x := by
  obtain ⟨V, a, rfl⟩ := Concrete.colimit_exists_rep (shDiagram s) x
  obtain ⟨R, g, _, ψ, h, ⟨b⟩⟩ := exists_specNbhd s V.unop
  refine ⟨R, g, inferInstance, ψ, h, (Scheme.ΓSpecIso R).hom ((shDiagram s).map b.op a), ?_⟩
  change ((Scheme.ΓSpecIso R).inv ≫ colimit.ι (shDiagram s) (op (specNbhd s R g ψ h)))
    ((Scheme.ΓSpecIso R).hom ((shDiagram s).map b.op a)) = _
  rw [CommRingCat.comp_apply, Iso.hom_inv_id_apply]
  exact colimit.w_apply (shDiagram s) b.op a

lemma map_ιR {V : Nbhd s} (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g]
    (ψ : R ⟶ CommRingCat.of Ω) (h : Spec.map ψ ≫ g = s) (b : specNbhd s R g ψ h ⟶ V) :
    (shDiagram s).map b.op ≫ (Scheme.ΓSpecIso R).hom ≫ ιR s R g ψ h =
      colimit.ι (shDiagram s) (op V) := by
  rw [ιR, ← colimit.w (shDiagram s) b.op]
  exact congrArg ((shDiagram s).map b.op ≫ ·)
    (Iso.hom_inv_id_assoc (Scheme.ΓSpecIso R) (colimit.ι (shDiagram s) (op (specNbhd s R g ψ h))))

lemma isUnit_of_shToΩ_ne_zero (x : OSh s) (hx : shToΩ s x ≠ 0) : IsUnit x := by
  obtain ⟨R, g, _, ψ, h, r, rfl⟩ := exists_ιR s x
  have hr : ψ r ≠ 0 := by
    rwa [← CommRingCat.comp_apply, ιR_shToΩ] at hx
  let T := CommRingCat.of (Localization.Away r)
  let τ : R ⟶ T := CommRingCat.ofHom (algebraMap R (Localization.Away r))
  have : Etale (Spec.map τ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway r)
  let ψ' : T ⟶ CommRingCat.of Ω :=
    CommRingCat.ofHom (IsLocalization.Away.lift (g := ψ.hom) r (isUnit_iff_ne_zero.mpr hr))
  have hτ : τ ≫ ψ' = ψ := by
    ext a
    exact IsLocalization.Away.lift_eq r (isUnit_iff_ne_zero.mpr hr) a
  obtain ⟨h', e⟩ := ιR_etaleExt s R T g ψ h τ ψ' hτ
  rw [← e, CommRingCat.comp_apply]
  exact (IsLocalization.Away.algebraMap_isUnit r).map _

lemma shToΩ_isUnit_iff (x : OSh s) : IsUnit x ↔ shToΩ s x ≠ 0 :=
  ⟨fun hx ↦ (hx.map (shToΩ s).hom).ne_zero, isUnit_of_shToΩ_ne_zero s x⟩

instance OSh.instNontrivial : Nontrivial (OSh s) := (shToΩ s).hom.domain_nontrivial

/-- The strict henselization at a geometric point is a local ring. -/
instance isLocalRing : IsLocalRing (OSh s) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    by_cases hx : shToΩ s x = 0
    · right
      rw [shToΩ_isUnit_iff, map_sub, map_one, hx, sub_zero]
      exact one_ne_zero
    · exact Or.inl ((shToΩ_isUnit_iff s x).2 hx)

lemma mem_maximalIdeal_iff (x : OSh s) :
    x ∈ IsLocalRing.maximalIdeal (OSh s) ↔ shToΩ s x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, shToΩ_isUnit_iff, not_not]

lemma exists_root_of_simple (f : (OSh s)[X]) (hf : f.Monic) (b : Ω)
    (hb : f.eval₂ (shToΩ s).hom b = 0) (hb' : f.derivative.eval₂ (shToΩ s).hom b ≠ 0) :
    ∃ a : OSh s, f.IsRoot a ∧ shToΩ s a = b := by
  obtain ⟨V, f₀, hf₀m, hf₀⟩ := ColimDescent.exists_monic_lift (colimit.isColimit (shDiagram s)) hf
  obtain ⟨R, g, _, ψ, h, ⟨c⟩⟩ := exists_specNbhd s V.unop
  let ρ : (shDiagram s).obj V ⟶ R := (shDiagram s).map c.op ≫ (Scheme.ΓSpecIso R).hom
  let fR : R[X] := f₀.map ρ.hom
  have hfR : fR.map (ιR s R g ψ h).hom = f := by
    rw [Polynomial.map_map, ← CommRingCat.hom_comp, Category.assoc, map_ιR]
    exact hf₀
  have hdR : (derivative fR).map (ιR s R g ψ h).hom = f.derivative := by
    rw [← derivative_map, hfR]
  have hfRψ (p : R[X]) :
      ∀ q : (OSh s)[X], p.map (ιR s R g ψ h).hom = q → p.eval₂ ψ.hom b = q.eval₂ (shToΩ s).hom b := by
    intro q hq
    rw [← hq, eval₂_map, ← CommRingCat.hom_comp, ιR_shToΩ]
  let P : StandardEtalePair R := ⟨fR, hf₀m.map _, derivative fR, 1, 0, 1, by simp⟩
  let : Algebra R Ω := ψ.hom.toAlgebra
  have H : P.HasMap b := by
    constructor
    · change fR.eval₂ ψ.hom b = 0
      rw [hfRψ fR f hfR]
      exact hb
    · change IsUnit ((derivative fR).eval₂ ψ.hom b)
      rw [hfRψ (derivative fR) f.derivative hdR]
      exact isUnit_iff_ne_zero.mpr hb'
  let T := CommRingCat.of P.Ring
  let τ : R ⟶ T := CommRingCat.ofHom (algebraMap R P.Ring)
  have : Etale (Spec.map τ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  let ψ' : T ⟶ CommRingCat.of Ω := CommRingCat.ofHom (P.lift b H).toRingHom
  have hτ : τ ≫ ψ' = ψ := by
    ext a
    exact (P.lift b H).commutes a
  obtain ⟨h', e⟩ := ιR_etaleExt s R T g ψ h τ ψ' hτ
  refine ⟨ιR s T (Spec.map τ ≫ g) ψ' h' P.X, ?_, ?_⟩
  · have hX : (fR.map τ.hom).eval P.X = 0 := by
      rw [← eval₂_eq_eval_map]
      exact P.hasMap_X.1
    rw [IsRoot, ← hfR, ← e, CommRingCat.hom_comp, ← Polynomial.map_map, eval_map_apply, hX,
      map_zero]
  · rw [← CommRingCat.comp_apply, ιR_shToΩ]
    exact P.lift_X b H

/-- The strict henselization at a geometric point is a henselian local ring. -/
instance henselianLocalRing : HenselianLocalRing (OSh s) where
  is_henselian f hf a₀ h₁ h₂ := by
    rw [mem_maximalIdeal_iff] at h₁
    have hb : f.eval₂ (shToΩ s).hom (shToΩ s a₀) = 0 := by
      rw [eval₂_at_apply]
      exact h₁
    have hb' : f.derivative.eval₂ (shToΩ s).hom (shToΩ s a₀) ≠ 0 := by
      rw [eval₂_at_apply]
      exact (shToΩ_isUnit_iff s _).1 h₂
    obtain ⟨a, ha, ha'⟩ := exists_root_of_simple s f hf _ hb hb'
    refine ⟨a, ha, ?_⟩
    rw [mem_maximalIdeal_iff, map_sub, ha', sub_self]

/-- The residue field of the strict henselization at a geometric point is separably closed. -/
instance isSepClosed_residueField : IsSepClosed (IsLocalRing.ResidueField (OSh s)) := by
  have hker : ∀ x ∈ IsLocalRing.maximalIdeal (OSh s), (shToΩ s).hom x = 0 :=
    fun x hx ↦ (mem_maximalIdeal_iff s x).1 hx
  let ι' : IsLocalRing.ResidueField (OSh s) →+* Ω :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal (OSh s)) (shToΩ s).hom hker
  have hι' : ι'.comp (IsLocalRing.residue (OSh s)) = (shToΩ s).hom :=
    Ideal.Quotient.lift_comp_mk _ _ _
  refine IsSepClosed.of_exists_root _ fun p hp hirr hsep ↦ ?_
  have hlift : p ∈ Polynomial.lifts (IsLocalRing.residue (OSh s)) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n ↦ Ideal.Quotient.mk_surjective _
  obtain ⟨f, hfp, -, hf⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hp
  have hdeg : (p.map ι').degree ≠ 0 := by
    rw [degree_map]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨b, hb⟩ := IsSepClosed.exists_root (p.map ι') hdeg (hsep.map)
  have hb₁ : p.eval₂ ι' b = 0 := by
    have := hb.eq_zero
    rwa [Polynomial.eval_map] at this
  have hb₂ : (derivative p).eval₂ ι' b ≠ 0 := hsep.eval₂_derivative_ne_zero ι' hb₁
  have e₁ : f.eval₂ (shToΩ s).hom b = p.eval₂ ι' b := by
    rw [← hfp, eval₂_map, hι']
  have e₂ : f.derivative.eval₂ (shToΩ s).hom b = (derivative p).eval₂ ι' b := by
    rw [← hfp, derivative_map, eval₂_map, hι']
  obtain ⟨a, ha, -⟩ := exists_root_of_simple s f hf b (e₁.trans hb₁) (e₂ ▸ hb₂)
  refine ⟨IsLocalRing.residue (OSh s) a, ?_⟩
  rw [← hfp, eval_map_apply, ha.eq_zero, map_zero]

end WeilConjectures.Etale


