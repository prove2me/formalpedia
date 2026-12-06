-- Prove2me | Definitions.hex_97.hex_a9.Def_WeilConjectures_CurveTrace_ShiftedConjugationSquare
-- name    : WeilConjectures_CurveTrace_ShiftedConjugationSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:25:22.343697+00:00
-- url     : https://prove2.me/theorems/97a9bdf3-b1ea-5209-9c2d-42bda021f46f
-- title:
--   A square of shifted morphisms, transported by a functor commuting with shifts and conjugated by isomorphisms
-- statement:
--   Let $F$ be a functor commuting with the shift by $\mathbb Z$, $e:A\to B[n]$ and $c:A\to I[n]$ shifted morphisms and $s:B\to I$ with $e$ followed by $s[n]$ equal to $c$. Let $\alpha:F(A)\cong A'$, $\beta:F(B)\cong B'$, and $u:B'\to J$, $v:F(I)\to J$ with $\beta\circ u=F(s)\circ v$ (diagrammatic order). Then
--   $$\alpha^{-1}\,F(e)\,\beta[n]\,u[n]\;=\;\alpha^{-1}\,F(c)\,v[n]$$
--   (composition in diagrammatic order, $F(e)$ the image of the shifted morphism).
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Shift.ShiftedHom
import Definitions.hex_56.hex_f6.Def_WeilConjectures_CurveTrace_ShiftedMapComposition

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A square of shifted morphisms, transported by a functor commuting with shifts and conjugated by isomorphisms -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  (F : C ⥤ D) [F.CommShift ℤ]
  {A B I : C} {A' B' J : D} {n : ℤ}
  (e : ShiftedHom A B n) (s : B ⟶ I) (c : ShiftedHom A I n)
  (he : e ≫ s⟦n⟧' = c) (α : F.obj A ≅ A') (β : F.obj B ≅ B')
  (u : B' ⟶ J) (v : F.obj I ⟶ J) (hu : β.hom ≫ u = F.map s ≫ v)

include he hu in
theorem shifted_conjugation_square :
    (α.inv ≫ ShiftedHom.map e F ≫ β.hom⟦n⟧') ≫ u⟦n⟧' =
      α.inv ≫ ShiftedHom.map c F ≫ v⟦n⟧' := by
  calc
    _ = α.inv ≫ ShiftedHom.map e F ≫ (β.hom ≫ u)⟦n⟧' := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = α.inv ≫ ShiftedHom.map e F ≫ (F.map s ≫ v)⟦n⟧' := by rw [hu]
    _ = α.inv ≫ ShiftedHom.map (e ≫ s⟦n⟧') F ≫ v⟦n⟧' := by
      rw [shifted_map_postcomp]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = _ := by rw [he]

end WeilConjectures.CurveTrace


