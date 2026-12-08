-- Prove2me | solution 3 for dTopCat.comp_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:31:18.645684+00:00
-- url     : https://prove2.me/submissions/c27889d9-6634-46ce-ab1b-6601ec44a355

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Elementwise
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
set_option autoImplicit true
open DirectedMap
open CategoryTheory
universe u
attribute [instance] dTopCat.str
open dTopCat
theorem solution {X Y Z : dTopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
  (f ≫ g : X → Z) x = g (f x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
