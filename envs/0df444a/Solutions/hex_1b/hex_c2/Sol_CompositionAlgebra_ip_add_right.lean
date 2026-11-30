-- Prove2me | solution 1 for CompositionAlgebra.ip_add_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:44:31.684906+00:00
-- url     : https://prove2.me/submissions/342c96ce-5013-425d-9b98-0dc53a2190d3

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_left

set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution (x y z : C) : ip x (y + z) = ip x y + ip x z := by simp [ip]
end CompositionAlgebra
