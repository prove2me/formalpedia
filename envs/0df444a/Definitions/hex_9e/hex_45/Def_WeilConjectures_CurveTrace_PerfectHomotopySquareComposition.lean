-- Prove2me | Definitions.hex_9e.hex_45.Def_WeilConjectures_CurveTrace_PerfectHomotopySquareComposition
-- name    : WeilConjectures_CurveTrace_PerfectHomotopySquareComposition
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:31.403465+00:00
-- url     : https://prove2.me/theorems/9e452271-8c0c-592f-b115-27b54f1ecc71
-- title:
--   Composition of squares commuting up to homotopy
-- statement:
--   Given maps of complexes $a,b,a',b'$ and $e_A,e_B,e_D$ with homotopies $a e_B\simeq e_A a'$ and $b e_D\simeq e_B b'$, there is a homotopy $(ab)e_D\simeq e_A a'b'$ (`homotopy_square_comp`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Category.Basic
import Definitions.hex_b3.hex_c0.Def_WeilConjectures_CurveTrace_PerfectDerivedMapComposition

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composition of squares commuting up to homotopy -/

noncomputable section
open CategoryTheory HomologicalComplex
namespace WeilConjectures.CurveTrace

variable {C : Type*} [Category* C] [Preadditive C] {I : Type*} {c : ComplexShape I}
  {A B D A' B' D' : HomologicalComplex C c}
  (eA : A ⟶ A') (eB : B ⟶ B') (eD : D ⟶ D')
  (a : A ⟶ B) (b : B ⟶ D) (a' : A' ⟶ B') (b' : B' ⟶ D')

def homotopy_square_comp (ha : Homotopy (a ≫ eB) (eA ≫ a'))
    (hb : Homotopy (b ≫ eD) (eB ≫ b')) :
    Homotopy ((a ≫ b) ≫ eD) (eA ≫ a' ≫ b') := by
  apply HomotopyCategory.homotopyOfEq
  let Q := HomotopyCategory.quotient C c
  have h₁ := HomotopyCategory.eq_of_homotopy _ _ ha
  have h₂ := HomotopyCategory.eq_of_homotopy _ _ hb
  simp only [Functor.map_comp] at h₁ h₂ ⊢
  exact comparison_maps_comp (Q.map eA) (Q.map eB) (Q.map eD)
    (Q.map a) (Q.map b) (Q.map a') (Q.map b') h₁ h₂

end WeilConjectures.CurveTrace


