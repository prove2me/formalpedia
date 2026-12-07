-- Prove2me | Definitions.hex_16.hex_ce.Def_WeilConjectures_CurveTrace_PerfectActionAdjunction
-- name    : WeilConjectures_CurveTrace_PerfectActionAdjunction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:34.167954+00:00
-- url     : https://prove2.me/theorems/16ce9b02-3c9a-5795-be3b-ebc633127b1c
-- title:
--   An adjunction between categories lifts to their categories of objects with a monoid action
-- statement:
--   For an adjunction $F\dashv G$ between categories $\mathcal C$ and $\mathcal D$ and a monoid $M$, `actionAdjunction adj M` is the adjunction $F_*\dashv G_*$ between the categories of $M$-actions in $\mathcal C$ and in $\mathcal D$ (Mathlib's `Action`), obtained by applying $F$ and $G$ objectwise; unit and counit are those of $F\dashv G$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An adjunction between categories lifts to their categories of objects with a monoid action -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

universe uC vC uD vD uM

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- The adjunction `F.mapAction M ⊣ G.mapAction M` induced on categories of `M`-actions by an adjunction `F ⊣ G`. -/
def actionAdjunction (adj : F ⊣ G) (M : Type uM) [Monoid M] :
    F.mapAction M ⊣ G.mapAction M where
  unit :=
    { app X := { hom := adj.unit.app X.V, comm := fun m => adj.unit.naturality (X.ρ m) }
      naturality X Y f := by
        ext
        exact adj.unit.naturality f.hom }
  counit :=
    { app X := { hom := adj.counit.app X.V, comm := fun m => adj.counit.naturality (X.ρ m) }
      naturality X Y f := by
        ext
        exact adj.counit.naturality f.hom }
  left_triangle_components X := by
    ext
    exact adj.left_triangle_components X.V
  right_triangle_components X := by
    ext
    exact adj.right_triangle_components X.V

end WeilConjectures.CurveTrace


