-- Prove2me | solution 1 for dTopCat.comp_app
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:18:37.460157+00:00
-- url     : https://prove2.me/submissions/cde745b4-e903-4cc0-a3d0-572435a0cee7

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
namespace dTopCat
theorem _root_.solution {X Y Z : dTopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
  (f ≫ g : X → Z) x = g (f x) := rfl
end dTopCat
