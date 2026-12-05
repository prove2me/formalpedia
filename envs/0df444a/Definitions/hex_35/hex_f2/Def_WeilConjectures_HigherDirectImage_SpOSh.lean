-- Prove2me | Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh
-- name    : WeilConjectures_HigherDirectImage_SpOSh
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:44.50486+00:00
-- url     : https://prove2.me/theorems/35f27367-cfe0-5d0f-a145-de9846685f4e
-- title:
--   The strict henselization represents the fibre functor
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. The file introduces `cPt`: the closed point $\operatorname{Spec}\Omega\to\operatorname{Spec}O^{sh}$, `cOver`, the functor `shFun` ($V\mapsto\operatorname{Hom}_S(\operatorname{Spec}O^{sh},V)$), `restrSh` (restriction to the closed point), `sigR` (flat) for affine neighbourhoods, proves that `restrSh` is an isomorphism (`isIso_restrSh`), and introduces `pointHomOfSh`: the morphism of geometric points given by a lift to $\operatorname{Spec}O^{sh}$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 75 (tag 0GJ2), specialization maps, p. 131. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS) and Lemma 33.1 (tag 04HX), p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_8c.hex_24.Def_WeilConjectures_HigherDirectImage_SpBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The strict henselization represents the fibre functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- The closed point of `Spec O^sh`. -/
abbrev cPt : Spec (.of Ω) ⟶ Spec (OSh s) := Spec.map (shToΩ s)

lemma spec_appTop_isoSpec_inv {R : CommRingCat.{u}} {X : Scheme.{u}} [IsAffine X]
    (f : Spec R ⟶ X) : Spec.map (f.appTop ≫ (Scheme.ΓSpecIso R).hom) ≫ X.isoSpec.inv = f := by
  rw [← cancel_mono X.isoSpec.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Scheme.isoSpec_hom_naturality, Scheme.isoSpec_Spec_hom, Spec.map_comp]

lemma cPt_sig (V : Nbhd s) [IsAffine V.1.left] : cPt s ≫ sig s V = V.2.left := by
  have : IsAffine ((Scheme.Etale.forget S).obj V.fst).left := ‹IsAffine V.1.left›
  rw [sig, ← Category.assoc, ← Spec.map_comp, ι_shToΩ, evalAt]
  exact spec_appTop_isoSpec_inv V.2.left

lemma sig_tc (V : Nbhd s) [IsAffine V.1.left] : sig s V ≫ V.1.hom = tc s := by
  obtain ⟨k, ⟨b⟩⟩ := exists_I₀_hom s V
  have : IsAffine ((J₀ s).obj k).1.left := ((incl s).obj k).2
  rw [← sig_comp s V ((J₀ s).obj k) b, Category.assoc]
  have hb : b.1.left ≫ V.1.hom = ((J₀ s).obj k).1.hom := MorphismProperty.Over.w b.1
  rw [hb, ← cD_π_app]
  exact htc s k

lemma cPt_tc : cPt s ≫ tc s = s := by
  let V := (J₀ s).obj (i₀ s)
  have : IsAffine V.1.left := ((incl s).obj (i₀ s)).2
  rw [← sig_tc s V, ← Category.assoc, cPt_sig]
  exact Over.w V.2

lemma cPt_default : cPt s default = IsLocalRing.closedPoint (OSh s) := by
  rw [cPt, Spec.map_apply]
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.comap_asIdeal]
  ext x
  have hbot : ∀ p : PrimeSpectrum Ω, p.asIdeal = ⊥ := fun p ↦ Ideal.eq_bot_of_prime _
  simp only [Ideal.mem_comap, hbot, Ideal.mem_bot]
  exact (mem_maximalIdeal_iff s x).symm

lemma eq_of_cPt_comp {V Y : Scheme.{u}} (q : V ⟶ Y) [Etale q] (a b : Spec (OSh s) ⟶ V)
    (hab : a ≫ q = b ≫ q) (hc : cPt s ≫ a = cPt s ≫ b) : a = b := by
  let d : Spec (OSh s) ⟶ pullback q q := pullback.lift a b hab
  let Δ := pullback.diagonal q
  have hcd : cPt s ≫ d = (cPt s ≫ a) ≫ Δ := by
    apply pullback.hom_ext
    · simp [d, Δ]
    · simp [d, Δ, hc]
  let O : (Spec (OSh s)).Opens := d ⁻¹ᵁ Δ.opensRange
  have hO : O = ⊤ := by
    have hmem : IsLocalRing.closedPoint (OSh s) ∈ O := by
      rw [← cPt_default]
      change d (cPt s default) ∈ Set.range Δ
      rw [← Scheme.Hom.comp_apply, hcd, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    exact (IsLocalRing.closed_point_mem_iff (R := OSh s)).1 hmem
  have hr : Set.range d ⊆ Set.range Δ := by
    rintro _ ⟨y, rfl⟩
    have : y ∈ O := hO ▸ trivial
    exact this
  let e := IsOpenImmersion.lift Δ d hr
  have he : e ≫ Δ = d := IsOpenImmersion.lift_fac Δ d hr
  have ha : a = e := calc
    a = d ≫ pullback.fst q q := (pullback.lift_fst a b hab).symm
    _ = e ≫ Δ ≫ pullback.fst q q := by rw [← he, Category.assoc]
    _ = e := by rw [pullback.diagonal_fst, Category.comp_id]
  have hb : b = e := calc
    b = d ≫ pullback.snd q q := (pullback.lift_snd a b hab).symm
    _ = e ≫ Δ ≫ pullback.snd q q := by rw [← he, Category.assoc]
    _ = e := by rw [pullback.diagonal_snd, Category.comp_id]
  rw [ha, hb]

/-- The closed point as a morphism over `S`. -/
abbrev cOver : Over.mk s ⟶ Over.mk (tc s) := Over.homMk (cPt s) (cPt_tc s)

/-- The functor `V ↦ Hom_S(Spec O^sh, V)` on étale `S`-schemes. -/
abbrev shFun : S.Etale ⥤ Type u :=
  Scheme.Etale.forget S ⋙ coyoneda.obj (op (Over.mk (tc s)))

/-- Restriction to the closed point, from `shFun` to the fibre functor. -/
def restrSh : shFun s ⟶ (Scheme.pointSmallEtale s).fiber :=
  Functor.whiskerLeft (Scheme.Etale.forget S) (coyoneda.map (cOver s).op)

lemma restrSh_app_left (V : S.Etale) (f : (shFun s).obj V) :
    ((restrSh s).app V f).left = cPt s ≫ f.left := rfl

/-- Affine étale neighbourhoods have affine total space. Registered as an instance. -/
instance instIsAffineLeftSchemeDiscretePUnitFstEtaleObjFiberPointSmallEtaleSpecNbhd (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : IsAffine (specNbhd s R g ψ h).1.left :=
  inferInstanceAs (IsAffine (Spec R))

/-- The morphism `Spec O^sh → Spec R` of an affine neighbourhood. -/
abbrev sigR (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : Spec (OSh s) ⟶ Spec R :=
  Spec.map (ιR s R g ψ h)

lemma sigR_eq (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : sigR s R g ψ h = sig s (specNbhd s R g ψ h) := by
  rw [sig, sigR, ιR, Spec.map_comp]
  exact congrArg (Spec.map _ ≫ ·) (Scheme.isoSpec_Spec_inv R).symm

lemma cPt_sigR (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : cPt s ≫ sigR s R g ψ h = Spec.map ψ := by
  rw [cPt, sigR, ← Spec.map_comp, ιR_shToΩ]

lemma sigR_tc (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : sigR s R g ψ h ≫ g = tc s := by
  rw [sigR_eq]
  exact sig_tc s (specNbhd s R g ψ h)

/-- `Spec O^sh → Spec R` is flat. Registered as an instance. -/
instance flat_sigR (R : CommRingCat.{u}) (g : Spec R ⟶ S) [Etale g] (ψ : R ⟶ CommRingCat.of Ω)
    (h : Spec.map ψ ≫ g = s) : Flat (sigR s R g ψ h) :=
  Flat.SpecMap_iff.2 (HenselNoeth.flat_ιR s R g ψ h)

lemma exists_lift (V : S.Etale) (l : (Scheme.pointSmallEtale s).fiber.obj V) :
    ∃ f : (shFun s).obj V, (restrSh s).app V f = l ∧ Flat f.left := by
  obtain ⟨R, g, _, ψ, h, ⟨b⟩⟩ := exists_specNbhd s ⟨V, l⟩
  have hb : b.1.left ≫ V.hom = g := MorphismProperty.Over.w b.1
  have hl : Spec.map ψ ≫ b.1.left = l.left := congrArg (fun x ↦ Over.Hom.left x) b.2
  have : Etale b.1.left := by
    have : Etale V.hom := V.prop
    have : Etale (b.1.left ≫ V.hom) := by rw [hb]; infer_instance
    exact Etale.of_comp _ V.hom
  refine ⟨Over.homMk (sigR s R g ψ h ≫ b.1.left) ?_, ?_, ?_⟩
  · change (sigR s R g ψ h ≫ b.1.left) ≫ V.hom = tc s
    rw [Category.assoc, hb, sigR_tc]
  · apply Over.OverMorphism.ext
    rw [restrSh_app_left]
    change cPt s ≫ sigR s R g ψ h ≫ b.1.left = l.left
    rw [← Category.assoc, cPt_sigR, hl]
  · change Flat (sigR s R g ψ h ≫ b.1.left)
    infer_instance

lemma restrSh_bijective (V : S.Etale) : Function.Bijective ((restrSh s).app V) := by
  refine ⟨fun f₁ f₂ h ↦ ?_, fun l ↦ ?_⟩
  · have : Etale V.hom := V.prop
    have h' := congrArg (fun x ↦ Over.Hom.left x) h
    simp only [restrSh_app_left] at h'
    apply Over.OverMorphism.ext
    exact eq_of_cPt_comp s V.hom f₁.left f₂.left ((Over.w f₁).trans (Over.w f₂).symm) h'
  · obtain ⟨f, hf, -⟩ := exists_lift s V l
    exact ⟨f, hf⟩

/-- Restriction to the closed point is an isomorphism. Registered as an instance. -/
instance isIso_restrSh : IsIso (restrSh s) := by
  have : ∀ V, IsIso ((restrSh s).app V) := fun V ↦
    (isIso_iff_bijective _).2 (restrSh_bijective s V)
  exact NatIso.isIso_of_isIso_app _

variable {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']

/-- The morphism of geometric points given by a lift to `Spec O^sh`. -/
def pointHomOfSh (τ : Spec (.of Ω') ⟶ Spec (OSh s)) {t : Spec (.of Ω') ⟶ S}
    (ht : τ ≫ tc s = t) : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s :=
  ⟨inv (restrSh s) ≫ Functor.whiskerLeft (Scheme.Etale.forget S)
    (coyoneda.map (Over.homMk τ ht : Over.mk t ⟶ Over.mk (tc s)).op)⟩

lemma pointHomOfSh_app (τ : Spec (.of Ω') ⟶ Spec (OSh s)) {t : Spec (.of Ω') ⟶ S}
    (ht : τ ≫ tc s = t) (V : S.Etale)
    (l : (Scheme.pointSmallEtale s).fiber.obj V) (f : (shFun s).obj V)
    (hf : (restrSh s).app V f = l) :
    ((pointHomOfSh s τ ht).hom.app V l).left = τ ≫ f.left := by
  have hinv : (inv (restrSh s)).app V l = f := by
    rw [← hf]
    exact congrFun (congrArg (fun φ ↦ φ.app V) (IsIso.hom_inv_id (restrSh s))) f
  change ((Over.homMk τ ht : Over.mk t ⟶ Over.mk (tc s)) ≫
    (inv (restrSh s)).app V l).left = _
  rw [hinv]
  rfl

end WeilConjectures.HigherDirectImage.Sp


