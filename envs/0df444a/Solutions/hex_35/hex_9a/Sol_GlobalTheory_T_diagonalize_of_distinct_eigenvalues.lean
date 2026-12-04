-- Prove2me | solution 1 for GlobalTheory.T.diagonalize_of_distinct_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:12:10.852616+00:00
-- url     : https://prove2.me/submissions/0db518ef-8eae-49ed-a1ce-8b202d388f5c

import Mathlib
import Definitions.hex_f6.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsGLConjEqDiagonalOfCharpolyEqProd
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_d6.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsGLConjEqDiagonalOfCharpolyEqProdStatement
import Theorems.hex_a7.hex_d1.Thm_GlobalTheory_exists_GL_conj_eq_diagonal_of_charpoly_eq_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {C : Type} [CommRing C] [IsLocalRing C] (A : Matrix (Fin 3) (Fin 3) C) (p : Fin 3 → C), (∀ a b, a ≠ b → IsUnit (p a - p b)) → A.charpoly = ∏ a, (X - Polynomial.C (p a)) → ∃ h : GL (Fin 3) C, (h : Matrix (Fin 3) (Fin 3) C) * A * ((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) = Matrix.diagonal p := by
  first | exact @GlobalTheory.exists_GL_conj_eq_diagonal_of_charpoly_eq_prod | exact GlobalTheory.exists_GL_conj_eq_diagonal_of_charpoly_eq_prod | (intros; apply GlobalTheory.exists_GL_conj_eq_diagonal_of_charpoly_eq_prod <;> assumption)
end _root_.GlobalTheory.T
