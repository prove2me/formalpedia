-- Prove2me | solution 1 for CompositionAlgebra.ip_add_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:32:49.363774+00:00
-- url     : https://prove2.me/submissions/317e0f03-b546-4ed9-aa98-695322b45c20

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs

set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution (x y z : C) : ip (x + y) z = ip x z + ip y z := by simp [ip]
end CompositionAlgebra
