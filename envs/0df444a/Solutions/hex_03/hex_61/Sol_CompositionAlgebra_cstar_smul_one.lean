-- Prove2me | solution 1 for CompositionAlgebra.cstar_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:49.514063+00:00
-- url     : https://prove2.me/submissions/b639af0e-6c4b-4af4-979d-b1c226076bd3

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_32.hex_a3.Thm_CompositionAlgebra_cstar_smul
attribute [local simp] CompositionAlgebra.cstar_one



set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution [Nontrivial C] (r : ℝ) : cstar (r • (1 : C)) = r • (1 : C) := by
  rw [cstar_smul, cstar_one]
end CompositionAlgebra
