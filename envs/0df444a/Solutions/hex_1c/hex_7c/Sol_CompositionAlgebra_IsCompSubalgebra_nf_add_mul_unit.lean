-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.nf_add_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:47.108143+00:00
-- url     : https://prove2.me/submissions/223dbe3b-8324-48a8-b5bd-faa6fc14a695

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_d2.hex_28.Thm_CompositionAlgebra_IsCompSubalgebra_ip_mul_unit
import Theorems.hex_89.hex_b8.Thm_CompositionAlgebra_comp
import Theorems.hex_97.hex_37.Thm_CompositionAlgebra_ip_symm
import Theorems.hex_0a.hex_fd.Thm_CompositionAlgebra_nf_add


set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
include hu hnu
omit [Nontrivial C] [FiniteDimensional ℝ C]
namespace CompositionAlgebra.IsCompSubalgebra
theorem _root_.solution {p : C} (hp : p ∈ A) {q : C} (hq : q ∈ A) :
    nf (p + q * u) = nf p + nf q := by
  rw [nf_add, ip_symm p (q * u), hA.ip_mul_unit hu hq hp, comp, hnu, mul_one]
  ring
end CompositionAlgebra.IsCompSubalgebra
