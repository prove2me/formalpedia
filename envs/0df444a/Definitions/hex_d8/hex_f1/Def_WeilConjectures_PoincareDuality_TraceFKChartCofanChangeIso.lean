-- Prove2me | Definitions.hex_d8.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKChartCofanChangeIso
-- name    : WeilConjectures_PoincareDuality_TraceFKChartCofanChangeIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:36.00829+00:00
-- url     : https://prove2.me/theorems/d8f186a5-dd8a-5bb0-9ea6-b107d770664d
-- title:
--   Transporting a coproduct along isomorphisms of its summands and of its vertex
-- statement:
--   If $B$ with injections $j_i:V_i\to B$ is a coproduct, and $e_i:U_i\cong V_i$, $w:A\cong B$ are isomorphisms, then $A$ with injections $e_i\,j_i\,w^{-1}$ is a coproduct of the $U_i$ (`chartCofanChangeIso`).
-- source:
--   Auxiliary material of this formalization (category theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Limits.Shapes.Products

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transporting a coproduct along isomorphisms of its summands and of its vertex -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.PoincareDuality.TraceFK

/-- A coproduct transported along isomorphisms of the summands and of the vertex is a coproduct. -/
def chartCofanChangeIso {C I : Type*} [Category* C] {U V : I → C} {A B : C}
    (e : ∀ i, U i ≅ V i) (w : A ≅ B) (j : ∀ i, V i ⟶ B)
    (h : IsColimit (Cofan.mk B j)) :
    IsColimit (Cofan.mk A (fun i ↦ (e i).hom ≫ j i ≫ w.inv)) := by
  let desc (t : Cofan U) : B ⟶ t.pt :=
    Cofan.IsColimit.desc h (fun i ↦ (e i).inv ≫ t.inj i)
  have fac (t : Cofan U) (i : I) :
      j i ≫ desc t = (e i).inv ≫ t.inj i :=
    Cofan.IsColimit.fac h _ i
  refine Cofan.IsColimit.mk _ (fun t ↦ w.hom ≫ desc t) ?_ ?_
  · intro t i
    change ((e i).hom ≫ j i ≫ w.inv) ≫ w.hom ≫ desc t = t.inj i
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [fac, Iso.hom_inv_id_assoc]
  · intro t m hm
    have hEq : w.inv ≫ m = desc t := by
      apply Cofan.IsColimit.hom_ext h
      intro i
      change j i ≫ w.inv ≫ m = j i ≫ desc t
      rw [fac]
      have hi := congrArg ((e i).inv ≫ ·) (hm i)
      change (e i).inv ≫ (((e i).hom ≫ j i ≫ w.inv) ≫ m) =
        (e i).inv ≫ t.inj i at hi
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hi
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using congrArg (w.hom ≫ ·) hEq

end WeilConjectures.PoincareDuality.TraceFK


