-- Prove2me | Definitions.hex_e4.hex_e2.Def_WeilConjectures_Etale_TorsorSpec
-- name    : WeilConjectures_Etale_TorsorSpec
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:59:00.730138+00:00
-- url     : https://prove2.me/theorems/e4e29c9e-dcf4-543a-ac88-206dcc91a20e
-- title:
--   Étale $R$-algebras as étale objects over $\operatorname{Spec}R$
-- statement:
--   - `ringOf m`: the ring map $T\to\Gamma(Y,\mathcal O)$ of $m:Y\to\operatorname{Spec}T$; `ptMap m y`: its composite to the residue field at $y$.
--   - `SpecR R` $=\operatorname{Spec}R$; étale algebras give étale morphisms of spectra (instance).
--   - `obj θ T`: for $Z\cong\operatorname{Spec}R$ and $T$ étale over $R$, $\operatorname{Spec}T$ as an étale $Z$-object; `homOf θ φ`: the map induced by an $R$-algebra map, functorially.
--   - `toTop W`: the unique map from an étale object to the final object.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_49.hex_c6.Def_WeilConjectures_Etale_LocallyConstantIdempotents

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale $R$-algebras as étale objects over $\operatorname{Spec}R$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Points

variable {Y : Scheme.{u}} {T : CommRingCat.{u}}

/-- The ring map `T → Γ(Y, ⊤)` of a morphism `Y ⟶ Spec T`. -/
def ringOf (m : Y ⟶ Spec T) : T ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso T).inv ≫ m.appTop

lemma eq_toSpecΓ_comp (m : Y ⟶ Spec T) : m = Y.toSpecΓ ≫ Spec.map (ringOf m) := by
  rw [ringOf, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

lemma ringOf_comp_Spec_map {T' : CommRingCat.{u}} (m : Y ⟶ Spec T) (ψ : T' ⟶ T) :
    ringOf (m ≫ Spec.map ψ) = ψ ≫ ringOf m := by
  rw [ringOf, ringOf, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- The ring map from `T` to the residue field at a point. -/
def ptMap (m : Y ⟶ Spec T) (y : Y) : T →+* Y.residueField y :=
  (ringOf m ≫ Y.presheaf.germ ⊤ y trivial ≫ Y.residue y).hom

lemma ptMap_comp_Spec_map {T' : CommRingCat.{u}} (m : Y ⟶ Spec T) (ψ : T' ⟶ T) (y : Y) :
    ptMap (m ≫ Spec.map ψ) y = (ptMap m y).comp ψ.hom := by
  rw [ptMap, ptMap, ringOf_comp_Spec_map]
  rfl

lemma mem_asIdeal_iff (m : Y ⟶ Spec T) (y : Y) (t : T) :
    t ∈ (m y).asIdeal ↔ ptMap m y t = 0 := by
  have h1 : (m y ∈ PrimeSpectrum.basicOpen t) ↔ y ∈ Y.basicOpen ((ringOf m).hom t) := by
    conv_lhs => rw [eq_toSpecΓ_comp m]
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    change (Spec.map (ringOf m)) (Y.toSpecΓ y) ∈ PrimeSpectrum.basicOpen t ↔
      Y.toSpecΓ y ∈ PrimeSpectrum.basicOpen ((ringOf m).hom t)
    rw [Spec.map_base]
    rfl
  rw [PrimeSpectrum.mem_basicOpen, Scheme.mem_basicOpen_top] at h1
  rw [← not_iff_not, h1, ← IsLocalRing.residue_ne_zero_iff_isUnit]
  rfl

end Points

variable {R : Type u} [CommRing R]

/-- The spectrum of a commutative ring, as a scheme. -/
abbrev SpecR (R : Type u) [CommRing R] : Scheme.{u} := Spec (CommRingCat.of R)

/-- The spectrum of an étale algebra map is étale. Registered as an instance. -/
instance etale_specMap_algebraMap (T : Type u) [CommRing T] [Algebra R T] [Algebra.Etale R T] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R T))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

variable {Z : Scheme.{u}} (θ : Z ≅ SpecR R)

/-- The spectrum of an étale `R`-algebra as an étale object over `Z ≅ Spec R`. -/
abbrev obj (T : Type u) [CommRing T] [Algebra R T] [Algebra.Etale R T] : Z.Etale :=
  Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ θ.inv)

variable {T T' T'' : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
  [CommRing T'] [Algebra R T'] [Algebra.Etale R T'] [CommRing T''] [Algebra R T'']
  [Algebra.Etale R T'']

/-- The map of étale objects induced by an `R`-algebra map. -/
def homOf (φ : T →ₐ[R] T') : obj θ T' ⟶ obj θ T :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ ≫ θ.inv = Spec.map _ ≫ θ.inv
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    exact φ.comp_algebraMap) trivial

@[simp] lemma homOf_left (φ : T →ₐ[R] T') :
    (homOf θ φ).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

lemma homOf_comp (φ : T →ₐ[R] T') (ψ : T' →ₐ[R] T'') :
    homOf θ ψ ≫ homOf θ φ = homOf θ (ψ.comp φ) := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma homOf_id : homOf θ (AlgHom.id R T) = 𝟙 (obj θ T) := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ = 𝟙 _
  exact Spec.map_id _

/-- The map from an étale object to the final object. -/
def toTop {X : Scheme.{u}} (W : X.Etale) : W ⟶ topEtale X :=
  MorphismProperty.Over.homMk W.hom (Category.comp_id _) trivial

lemma toTop_unique {X : Scheme.{u}} {W : X.Etale} (f g : W ⟶ topEtale X) : f = g := by
  apply MorphismProperty.Over.Hom.ext
  have hf : f.left ≫ 𝟙 X = W.hom := MorphismProperty.Over.w f
  have hg : g.left ≫ 𝟙 X = W.hom := MorphismProperty.Over.w g
  exact (Category.comp_id f.left).symm.trans (hf.trans (hg.symm.trans (Category.comp_id g.left)))

end WeilConjectures.Etale.Torsor


