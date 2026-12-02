-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.eq_source_or_eq_target_of_kirchhoffIncidence_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:00:04.556427+00:00
-- url     : https://prove2.me/submissions/226b2005-04b6-4090-8a8c-46bee191fdba

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Theorems.hex_82.hex_1c.Thm_SquareMaximality_Multigraph_LabeledMultigraph_kirchhoffIncidence_eq_zero_of_ne

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped BigOperators Matrix Polynomial
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidableEqE
attribute [local instance 100] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidable
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution
    {v : V} {e : E} (h : G.kirchhoffIncidence v e ≠ 0) :
    v = G.kirchhoffSource e ∨ v = G.kirchhoffTarget e := by
  by_contra hnot
  push Not at hnot
  exact h (G.kirchhoffIncidence_eq_zero_of_ne v e hnot.1 hnot.2)
end SquareMaximality.Multigraph.LabeledMultigraph
