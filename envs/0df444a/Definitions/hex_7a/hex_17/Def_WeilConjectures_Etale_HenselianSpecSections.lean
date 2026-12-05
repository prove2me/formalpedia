-- Prove2me | Definitions.hex_7a.hex_17.Def_WeilConjectures_Etale_HenselianSpecSections
-- name    : WeilConjectures_Etale_HenselianSpecSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:58:47.447332+00:00
-- url     : https://prove2.me/theorems/7a17b052-7c01-59bc-9a3f-f32795ab27cb
-- title:
--   Sections of affine étale schemes over a henselian pair
-- statement:
--   Let $A\to B$ be ring maps (universe $u$).
--   - `specStruct A B`: the structure morphism $\operatorname{Spec}B\to\operatorname{Spec}A$.
--   - `specAlgHomEquiv R`: $A$-algebra maps $B\to R$ correspond to morphisms $\operatorname{Spec}R\to\operatorname{Spec}B$ over $\operatorname{Spec}A$.
--   - `specMk I`: the closed immersion $\operatorname{Spec}A/I\to\operatorname{Spec}A$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_99.hex_20.Def_FiniteFields_Etale_HenselianEtaleEquivalence_Equivalence
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of affine étale schemes over a henselian pair -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u

variable {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]

/-- The structure morphism `Spec B → Spec A` of an `A`-algebra. -/
abbrev specStruct (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- `A`-algebra maps `B → R` as morphisms `Spec R → Spec B` over `Spec A`. -/
def specAlgHomEquiv (R : Type u) [CommRing R] [Algebra A R] :
    (B →ₐ[A] R) ≃ {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B) //
      t ≫ specStruct A B = specStruct A R} where
  toFun φ := ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap⟩
  invFun t :=
    { toRingHom := (Spec.preimage t.1).hom
      commutes' := fun a ↦ by
        have h := t.2
        rw [← Spec.map_preimage t.1, ← Spec.map_comp, Spec.map_inj] at h
        exact congrArg (fun φ : CommRingCat.of A ⟶ CommRingCat.of R ↦ φ.hom a) h }
  left_inv φ := by
    ext b
    change (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom b = φ b
    rw [Spec.preimage_map]
    rfl
  right_inv t := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (Spec.preimage t.1).hom) = t.1
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]

@[simp]
lemma specAlgHomEquiv_apply_coe (R : Type u) [CommRing R] [Algebra A R] (φ : B →ₐ[A] R) :
    (specAlgHomEquiv R φ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B)) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

variable (I : Ideal A)

/-- The closed immersion `Spec (A/I) → Spec A`. -/
abbrev specMk : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

end WeilConjectures.Etale.HenselPair


