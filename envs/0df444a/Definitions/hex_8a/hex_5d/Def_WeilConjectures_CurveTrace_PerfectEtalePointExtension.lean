-- Prove2me | Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension
-- name    : WeilConjectures_CurveTrace_PerfectEtalePointExtension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:40.879269+00:00
-- url     : https://prove2.me/theorems/8a5d37e8-fe9f-5ff7-871e-2dcba86e8415
-- title:
--   Stalks do not change under extension of separably closed fields
-- statement:
--   - A section of an étale morphism is an open immersion, and two sections over a field agreeing at the point coincide; over a separably closed $\Omega$, sections over $\operatorname{Spec}\Omega$ correspond to points over any extension $K$.
--   - `liftMap`, `pointLiftEquiv`: fibre points of an étale $V$ over $s$ and over $r\circ s$; `fibreMapNat`, `fibreIso`: the neighbourhood functors of $s$ and $r\circ s$ agree for $K$ separably closed; `sheafIso`: so do the stalk functors.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks do not change under extension of separably closed fields -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.EtalePointExtension

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance open_after_etale :
    MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @AlgebraicGeometry.Etale :=
  MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    (fun _ _ f hf => by
      let : AlgebraicGeometry.Etale f := hf
      exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f)))

theorem section_open {S Y : Scheme.{0}} (f : Y ⟶ S) [AlgebraicGeometry.Etale f]
    (u : S ⟶ Y) (hu : u ≫ f = 𝟙 S) : IsOpenImmersion u := by
  have h : IsOpenImmersion (u ≫ f) := by rw [hu]; infer_instance
  exact MorphismProperty.of_postcomp @IsOpenImmersion (W' := @AlgebraicGeometry.Etale)
    u f (inferInstanceAs (AlgebraicGeometry.Etale f)) h

variable {Ω K : Type} [Field Ω] [Field K]

theorem section_eq_of_point {Y : Scheme.{0}} (f : Y ⟶ Spec (.of Ω))
    [AlgebraicGeometry.Etale f] (u v : Spec (.of Ω) ⟶ Y)
    (hu : u ≫ f = 𝟙 _) (hv : v ≫ f = 𝟙 _)
    (hp : u (default : Spec (.of Ω)) = v (default : Spec (.of Ω))) : u = v := by
  let : IsOpenImmersion u := section_open f u hu
  have hrange : Set.range v ⊆ Set.range u := by
    rintro _ ⟨p, rfl⟩
    refine ⟨default, ?_⟩
    rw [show p = (default : Spec (.of Ω)) from Subsingleton.elim _ _]
    exact hp
  let l := IsOpenImmersion.lift u v hrange
  have hl : l ≫ u = v := IsOpenImmersion.lift_fac _ _ _
  have h := congrArg (fun a : Spec (.of Ω) ⟶ Y => a ≫ f) hl
  rw [Category.assoc, hu, Category.comp_id, hv] at h
  rw [h, Category.id_comp] at hl
  exact hl

variable [IsSepClosed Ω]

theorem sections_bijective {Y : Scheme.{0}} (f : Y ⟶ Spec (.of Ω))
    [AlgebraicGeometry.Etale f] (r : Spec (.of K) ⟶ Spec (.of Ω)) :
    Function.Bijective (fun u : FibPt f (𝟙 (Spec (.of Ω))) =>
      (⟨r ≫ u.val, by rw [Category.assoc, u.property, Category.comp_id]⟩ : FibPt f r)) := by
  constructor
  · intro u v huv
    apply Subtype.ext
    apply section_eq_of_point f u.val v.val u.property v.property
    have h := congrArg (fun a : Spec (.of K) ⟶ Y => a (default : Spec (.of K)))
      (congrArg Subtype.val huv)
    simpa only [Scheme.Hom.comp_apply,
      Subsingleton.elim (r (default : Spec (.of K))) (default : Spec (.of Ω))] using h
  · intro a
    obtain ⟨u, hu, hup⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (𝟙 _)
      (a.val (default : Spec (.of K))) (Subsingleton.elim _ _)
    let : IsOpenImmersion u := section_open f u hu
    have hrange : Set.range a.val ⊆ Set.range u := by
      rintro _ ⟨p, rfl⟩
      refine ⟨default, ?_⟩
      rw [show p = (default : Spec (.of K)) from Subsingleton.elim _ _]
      exact hup
    let l := IsOpenImmersion.lift u a.val hrange
    have hl : l ≫ u = a.val := IsOpenImmersion.lift_fac _ _ _
    have h := congrArg (fun b : Spec (.of K) ⟶ Y => b ≫ f) hl
    rw [Category.assoc, hu, Category.comp_id, a.property] at h
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    change r ≫ u = a.val
    exact (congrArg (fun q : Spec (.of K) ⟶ Spec (.of Ω) => q ≫ u) h).symm.trans hl

variable {X : Scheme.{0}} (s : Spec (.of Ω) ⟶ X) (r : Spec (.of K) ⟶ Spec (.of Ω))

/-- A fibre point over `s` composed with `r`. -/
def liftMap (V : X.Etale) (a : FibPt V.hom s) : FibPt V.hom (r ≫ s) :=
  ⟨r ≫ a.val, by rw [Category.assoc, a.property]⟩

theorem lifts_bijective (V : X.Etale) : Function.Bijective (liftMap s r V) := by
  let p : pullback V.hom s ⟶ Spec (.of Ω) := pullback.snd V.hom s
  let : AlgebraicGeometry.Etale V.hom := V.prop
  constructor
  · intro a b hab
    let a' : FibPt p (𝟙 _) :=
      ⟨pullback.lift a.val (𝟙 _) (by simp [a.property]), pullback.lift_snd _ _ _⟩
    let b' : FibPt p (𝟙 _) :=
      ⟨pullback.lift b.val (𝟙 _) (by simp [b.property]), pullback.lift_snd _ _ _⟩
    have h : a' = b' := (sections_bijective p r).injective (Subtype.ext (by
      apply pullback.hom_ext
      · simpa [a', b', liftMap, Category.assoc] using congrArg Subtype.val hab
      · simp [a', b', Category.assoc]))
    apply Subtype.ext
    have h' := congrArg (fun z : FibPt p (𝟙 _) => z.val ≫ pullback.fst V.hom s) h
    simpa [a', b'] using h'
  · intro a
    let z : FibPt p r := ⟨pullback.lift a.val r a.property, pullback.lift_snd _ _ _⟩
    obtain ⟨u, hu⟩ := (sections_bijective p r).surjective z
    let b : FibPt V.hom s := ⟨u.val ≫ pullback.fst V.hom s, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, u.property, Category.id_comp]⟩
    refine ⟨b, Subtype.ext ?_⟩
    have h := congrArg (fun z : FibPt p r => z.val ≫ pullback.fst V.hom s) hu
    simpa [liftMap, b, z, Category.assoc] using h

/-- Points of the neighbourhood functor as fibre points. -/
def pointLiftEquiv (V : X.Etale) : (Scheme.pointSmallEtale s).fiber.obj V ≃ FibPt V.hom s where
  toFun a := ⟨a.left, Over.w a⟩
  invFun a := Over.homMk a.val a.property
  left_inv _ := rfl
  right_inv _ := rfl

variable [IsSepClosed K]

/-- The natural map between the neighbourhood functors of `s` and `r ≫ s`. -/
def fibreMapNat : (Scheme.pointSmallEtale s).fiber ⟶
    (Scheme.pointSmallEtale (r ≫ s)).fiber where
  app V := ↾fun a => Over.homMk (r ≫ a.left) (by
    rw [Category.assoc, Over.w a]
    rfl)
  naturality V W f := by
    ext a
    apply Over.OverMorphism.ext
    exact (Category.assoc r a.left f.left).symm

theorem fibreMapNat_bijective (V : X.Etale) : Function.Bijective ((fibreMapNat s r).app V) := by
  let a := pointLiftEquiv s V
  let b := pointLiftEquiv (r ≫ s) V
  have h := b.symm.bijective.comp ((lifts_bijective s r V).comp a.bijective)
  exact h

/-- The neighbourhood functors of `s` and `r ≫ s` are isomorphic. -/
def fibreIso : (Scheme.pointSmallEtale s).fiber ≅ (Scheme.pointSmallEtale (r ≫ s)).fiber :=
  NatIso.ofComponents
    (fun V => (Equiv.ofBijective ((fibreMapNat s r).app V) (fibreMapNat_bijective s r V)).toIso)
    (fun f => (fibreMapNat s r).naturality f)

/-- Stalk functors at `s` and `r ≫ s` are isomorphic. -/
def sheafIso : (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1}) ≅
    (Scheme.pointSmallEtale (r ≫ s)).sheafFiber :=
  sheafFiberIsoOfIso (pointIsoOfFiberIso _ _ (fibreIso s r))

end WeilConjectures.CurveTrace.EtalePointExtension


