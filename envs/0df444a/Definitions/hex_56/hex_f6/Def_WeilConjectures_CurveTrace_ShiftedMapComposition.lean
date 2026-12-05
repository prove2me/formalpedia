-- Prove2me | Definitions.hex_56.hex_f6.Def_WeilConjectures_CurveTrace_ShiftedMapComposition
-- name    : WeilConjectures_CurveTrace_ShiftedMapComposition
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:53.280875+00:00
-- url     : https://prove2.me/theorems/56f641dc-8cc7-566f-94be-6d956c210a71
-- title:
--   Image of shifted morphisms under a functor commuting with shifts: compatibility with composition
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be a functor commuting with the shift by $\mathbb Z$, and $n\in\mathbb Z$. For $f:X\to Y$ and a shifted morphism $g:Y\to Z[n]$, the image of $f\circ g$ is $F(f)$ followed by the image of $g$. For a shifted morphism $f:X\to Y[n]$ and $g:Y\to Z$, the image of $f$ followed by $g[n]$ is the image of $f$ followed by $F(g)[n]$.
--
--   **Formalization Note.** Shifted morphisms are Mathlib's `ShiftedHom`, their image is `ShiftedHom.map`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Shift.ShiftedHom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Image of shifted morphisms under a functor commuting with shifts: compatibility with composition -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  {X Y Z : C} {n : ℤ} (F : C ⥤ D) [F.CommShift ℤ]

theorem shifted_map_precomp (f : X ⟶ Y) (g : ShiftedHom Y Z n) :
    ShiftedHom.map (f ≫ g) F = F.map f ≫ ShiftedHom.map g F := by
  rw [← ShiftedHom.mk₀_comp 0 rfl f g, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.mk₀_comp]

theorem shifted_map_postcomp (f : ShiftedHom X Y n) (g : Y ⟶ Z) :
    ShiftedHom.map (f ≫ g⟦n⟧') F = ShiftedHom.map f F ≫ (F.map g)⟦n⟧' := by
  rw [← ShiftedHom.comp_mk₀ f 0 rfl g, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.comp_mk₀]

end WeilConjectures.CurveTrace


