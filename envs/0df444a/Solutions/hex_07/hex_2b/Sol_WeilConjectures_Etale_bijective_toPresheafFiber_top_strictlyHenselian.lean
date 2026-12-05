-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_toPresheafFiber_top_strictlyHenselian
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:27.293058+00:00
-- url     : https://prove2.me/submissions/a5c31ede-e8c1-41b0-881b-9e979adcb597

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Theorems.hex_84.hex_0e.Thm_WeilConjectures_Etale_exists_retraction_of_etale_strictlyHenselian

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_toPresheafFiber_top_strictlyHenselian`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Opposite FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.Etale

private theorem exists_section {R : Type} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (c : R →+* Ω) (hc : ∀ r : R, c r = 0 ↔ r ∈ maximalIdeal R) (V : (Spec (.of R)).Etale)
    (v : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).fiber.obj V) :
    ∃ σ : topEtale (Spec (.of R)) ⟶ V,
      (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).fiber.map σ
        (topPt (s := Spec.map (CommRingCat.ofHom c))) = v := by
  let s : Spec (.of Ω) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom c)
  let y : Spec (.of Ω) ⟶ V.left := v.left
  have hy : y ≫ V.hom = s := Over.w v
  obtain ⟨A, j, hj, hmem, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := y default) (U := ⊤) (by simp)
  have hr : Set.range y ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  let y' : Spec (.of Ω) ⟶ Spec A := IsOpenImmersion.lift j y hr
  have hy' : y' ≫ j = y := IsOpenImmersion.lift_fac j y hr
  have hVet : AlgebraicGeometry.Etale V.hom := V.prop
  have hjet : AlgebraicGeometry.Etale (j ≫ V.hom) := inferInstance
  let φA : CommRingCat.of R ⟶ A := Spec.preimage (j ≫ V.hom)
  have hφA : Spec.map φA = j ≫ V.hom := Spec.map_preimage _
  let v' : A ⟶ CommRingCat.of Ω := Spec.preimage y'
  have hv' : Spec.map v' = y' := Spec.map_preimage _
  have hRA : φA.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale), hφA]
    exact hjet
  let _ : Algebra R A := φA.hom.toAlgebra
  have : Algebra.Etale R A := hRA
  let _ : Algebra R Ω := c.toAlgebra
  have hcomp : φA ≫ v' = CommRingCat.ofHom c := by
    apply Spec.map_injective
    rw [Spec.map_comp, hv', hφA, ← Category.assoc, hy', hy]
  let w : A →ₐ[R] Ω :=
    { v'.hom with
      commutes' := fun r ↦ by
        change v'.hom (φA.hom r) = c r
        rw [← CommRingCat.comp_apply, hcomp]
        rfl }
  obtain ⟨τ, hτ⟩ := exists_retraction_of_etale_strictlyHenselian (R := R) (A := A) (Ω := Ω)
    hc w
  let τ' : A ⟶ CommRingCat.of R := CommRingCat.ofHom τ.toRingHom
  have hτφ : φA ≫ τ' = 𝟙 _ := by
    ext r
    exact τ.commutes r
  have hτc : τ' ≫ CommRingCat.ofHom c = v' := by
    ext a
    exact congrArg (fun g : A →ₐ[R] Ω ↦ g a) hτ
  let σ₀ : Spec (.of R) ⟶ V.left := Spec.map τ' ≫ j
  have hσ₀ : σ₀ ≫ V.hom = 𝟙 _ := by
    change Spec.map τ' ≫ j ≫ V.hom = 𝟙 _
    rw [← hφA, ← Spec.map_comp, hτφ, Spec.map_id]
  refine ⟨MorphismProperty.Over.homMk σ₀ hσ₀ trivial, ?_⟩
  apply Over.OverMorphism.ext
  change s ≫ σ₀ = y
  change Spec.map (CommRingCat.ofHom c) ≫ Spec.map τ' ≫ j = y
  rw [← Category.assoc, ← Spec.map_comp, hτc, hv', hy']

/-- Global sections equal the closed stalk over a strictly henselian ring -/
theorem _root_.solution {R : Type} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (c : R →+* Ω) (hc : ∀ r : R, c r = 0 ↔ r ∈ maximalIdeal R)
    (F : SmallEtaleAbelianSheaf (Spec (.of R))) :
    Function.Bijective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).toPresheafFiber
      (topEtale (Spec (.of R))) (topPt (s := Spec.map (CommRingCat.ofHom c))) F.obj) := by
  let Φ := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))
  have hid : ∀ g : topEtale (Spec (.of R)) ⟶ topEtale (Spec (.of R)), g = 𝟙 _ := by
    intro g
    apply MorphismProperty.Over.Hom.ext
    have h : g.left ≫ 𝟙 _ = 𝟙 _ := Over.w g.toCommaMorphism
    rw [Category.comp_id] at h
    exact h
  constructor
  · intro z₁ z₂ h
    obtain ⟨Y, f, y, hy, hz⟩ := (Φ.toPresheafFiber_eq_iff' _ _ z₁ z₂).1 h
    obtain ⟨σ, -⟩ := exists_section c hc Y y
    have h1 := congrArg (F.obj.map σ.op) hz
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, hid (σ ≫ f), op_id, CategoryTheory.Functor.map_id] at h1
    simpa using h1
  · intro p
    obtain ⟨X, x, z, rfl⟩ := Φ.toPresheafFiber_jointly_surjective p
    obtain ⟨σ, hσ⟩ := exists_section c hc X x
    refine ⟨F.obj.map σ.op z, ?_⟩
    rw [← hσ]
    exact Φ.toPresheafFiber_w_apply σ _ F.obj z

end WeilConjectures.Etale
end

end
