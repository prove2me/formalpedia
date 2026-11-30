-- Prove2me | solution 1 for CompositionAlgebra.cstar_cstar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:21.179695+00:00
-- url     : https://prove2.me/submissions/a6f50c7c-93a1-4bb5-a23b-1e229497c810

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Theorems.hex_ad.hex_09.Thm_CompositionAlgebra_cstar_apply
import Theorems.hex_5b.hex_e0.Thm_CompositionAlgebra_ip_cstar_one

set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution [Nontrivial C] (x : C) : cstar (cstar x) = x := by
  have h : ip (cstar x) (1 : C) = ip x 1 := ip_cstar_one x
  change (2 * ip (cstar x) 1) • (1 : C) - cstar x = x
  rw [h, cstar_apply]
  abel
end CompositionAlgebra
