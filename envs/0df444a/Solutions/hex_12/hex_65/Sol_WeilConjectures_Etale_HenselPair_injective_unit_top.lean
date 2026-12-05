-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.injective_unit_top
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:25.125152+00:00
-- url     : https://prove2.me/submissions/b5cd5e67-1241-46d2-b750-8932bee3977e

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.injective_unit_top`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u

set_option backward.isDefEq.respectTransparency.types false

open WeilConjectures.Etale

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- Global sections inject into sections over a subscheme meeting no proper open neighbourhood -/
theorem _root_.solution
    (hZ : ∀ U : Set X, IsOpen U → Set.range i ⊆ U → U = Set.univ)
    (F : SmallEtaleAbelianSheaf X) :
    Function.Injective
      (((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app (op (topEtale X))) := by
  intro σ₁ σ₂ h

  have hgerm : ∀ z : Z, ∃ (Y : X.Etale) (f : Y ⟶ topEtale X)
      (y : (Scheme.pointSmallEtale (geomPt Z z ≫ i)).fiber.obj Y),
      F.obj.map f.op σ₁ = F.obj.map f.op σ₂ := by
    intro z
    let Φ := Scheme.pointSmallEtale (geomPt Z z ≫ i)
    let x : Φ.fiber.obj (topEtale X) := topPt (s := geomPt Z z ≫ i)
    have key := toPresheafFiber_sheafFiberPullbackIso_hom i (geomPt Z z) F (topEtale X) x
    have e1 : (Φ.toPresheafFiber (topEtale X) x F.obj ≫
        (sheafFiberPullbackIso i (geomPt Z z)).hom.app F) σ₁ =
        (Φ.toPresheafFiber (topEtale X) x F.obj ≫
        (sheafFiberPullbackIso i (geomPt Z z)).hom.app F) σ₂ := by
      rw [key]
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e1
    have heq := (ConcreteCategory.bijective_of_isIso
        ((sheafFiberPullbackIso i (geomPt Z z)).hom.app F)).1 e1
    obtain ⟨Y, f, y, -, hf⟩ :=
      (GrothendieckTopology.Point.toPresheafFiber_eq_iff' Φ (topEtale X) x σ₁ σ₂).1 heq
    exact ⟨Y, f, y, hf⟩
  choose Y f y hf using hgerm

  have hrange : ∀ z, Set.range (f z).left = Set.range (Y z).hom := fun z ↦ by
    have h1 : (f z).left ≫ (topEtale X).hom = (Y z).hom := by simpa using (f z).w
    rw [← h1]
    rfl
  have hcov : ⋃ z, Set.range (f z).left = Set.univ := by
    apply hZ
    · refine isOpen_iUnion fun z ↦ ?_
      rw [hrange]
      exact (Y z).hom.isOpenMap.isOpen_range
    · rintro _ ⟨z, rfl⟩
      refine Set.mem_iUnion.2 ⟨z, ?_⟩
      rw [hrange]
      let d : Spec (CommRingCat.of (SeparableClosure (Z.residueField z))) := default
      refine ⟨(y z).left d, ?_⟩
      have hw : (y z).left ≫ (Y z).hom = geomPt Z z ≫ i := Over.w (y z)
      have h2 : ((y z).left ≫ (Y z).hom) d = (geomPt Z z ≫ i) d := by rw [hw]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, geomPt_default] at h2
      exact h2
  exact isSeparated_ofArrows F f hcov hf

end WeilConjectures.Etale.HenselPair
end

end
