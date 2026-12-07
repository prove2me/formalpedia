-- Prove2me | solution 2 for dTopCat.comp_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:00.522109+00:00
-- url     : https://prove2.me/submissions/e51dbfe6-54c1-4585-bdb6-67362a1df702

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
