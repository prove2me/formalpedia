-- Prove2me | Definitions.hex_b3.hex_c0.Def_WeilConjectures_CurveTrace_PerfectDerivedMapComposition
-- name    : WeilConjectures_CurveTrace_PerfectDerivedMapComposition
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:44.61233+00:00
-- url     : https://prove2.me/theorems/b3c0c0fa-7acf-5d5e-a4f2-4b71c3edc48f
-- title:
--   Composing two commutative squares
-- statement:
--   In a category, if $a\,e_B=e_A\,a'$ and $b\,e_D=e_B\,b'$ (composition written left to right), then $(a\,b)\,e_D=e_A\,a'\,b'$.
-- source:
--   Auxiliary material of this formalization (category theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Category.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composing two commutative squares -/

open CategoryTheory
namespace WeilConjectures.CurveTrace

universe u v

theorem comparison_maps_comp {C : Type u} [Category.{v} C]
    {A B D A' B' D' : C} (eA : A ⟶ A') (eB : B ⟶ B') (eD : D ⟶ D')
    (a : A ⟶ B) (b : B ⟶ D) (a' : A' ⟶ B') (b' : B' ⟶ D')
    (ha : a ≫ eB = eA ≫ a') (hb : b ≫ eD = eB ≫ b') :
    (a ≫ b) ≫ eD = eA ≫ a' ≫ b' := by
  rw [Category.assoc, hb, ← Category.assoc a, ha, Category.assoc]

end WeilConjectures.CurveTrace


