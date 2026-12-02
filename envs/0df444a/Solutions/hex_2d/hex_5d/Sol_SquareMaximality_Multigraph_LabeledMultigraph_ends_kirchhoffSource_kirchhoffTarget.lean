-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.ends_kirchhoffSource_kirchhoffTarget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:59:11.676514+00:00
-- url     : https://prove2.me/submissions/c0b3b618-0206-4606-87d6-ba7d81ff0dfa

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof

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
omit [DecidableEq V]
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (e : E) :
    G.ends e = s(G.kirchhoffSource e, G.kirchhoffTarget e) := by
  symm
  exact (G.ends e).out_eq
end SquareMaximality.Multigraph.LabeledMultigraph
