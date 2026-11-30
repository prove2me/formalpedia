-- Prove2me | solution 1 for CompositionAlgebra.mem_double_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:31.179074+00:00
-- url     : https://prove2.me/submissions/e5e6f13a-14c2-427d-8614-6f8d633e53d0

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_36.hex_28.Thm_CompositionAlgebra_le_double

set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
omit [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C] [FiniteDimensional ℝ C]
namespace CompositionAlgebra
theorem _root_.solution {A : Submodule ℝ C} {u x : C} (hx : x ∈ A) : x ∈ double A u :=
  le_double A u hx
end CompositionAlgebra
