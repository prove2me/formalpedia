-- Prove2me | Definitions.hex_6b.hex_40.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCoversComplement
-- name    : WeilConjectures_P1Proper_ClosedFibreFiniteCoversComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:28.006276+00:00
-- url     : https://prove2.me/theorems/6b401a71-3de4-5776-a2e7-059d56505381
-- title:
--   Restriction of morphisms over a scheme to the closed fibre
-- statement:
--   For a proper $f:X\to\operatorname{Spec}A$ with closed fibre $X_0$ and finite étale maps $p:E\to X$, restriction of $X$-morphisms to $X_0$ (`resHom`) preserves identities and composition (`resHom_id`, `resHom_comp`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_P1Proper_ClosedFibreFiniteCovers`, holding declarations of the same source module that the published file lacks.
-- source:
--   Stacks Project, Tag 0A48; formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of morphisms over a scheme to the closed fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

section Unique

variable {Y W : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of A)) [IsProper g]
  (π : W ⟶ Y) [IsFinite π] [AlgebraicGeometry.Etale π]

end Unique

variable {U U' U'' : Scheme.{u}} (p : U ⟶ X) (p' : U' ⟶ X) (p'' : U'' ⟶ X)

lemma resHom_id : resHom f p p ⟨𝟙 U, by simp⟩ = ⟨𝟙 _, by simp⟩ := by
  apply Subtype.ext
  apply pullback.hom_ext <;> simp [resHom]

lemma resHom_comp (g : OverHom p p') (g' : OverHom p' p'') :
    resHom f p p'' ⟨g.1 ≫ g'.1, by simp [g.2, g'.2]⟩ =
      ⟨(resHom f p p' g).1 ≫ (resHom f p' p'' g').1, by simp [(resHom f p' p'' g').2,
        (resHom f p p' g).2]⟩ := by
  apply Subtype.ext
  apply pullback.hom_ext <;> simp [resHom]

variable [IsProper f] [IsFinite p] [IsFinite p'] [AlgebraicGeometry.Etale p']

variable [IsNoetherianRing A] [HenselianLocalRing A]

end WeilConjectures.P1Proper.FFaith


