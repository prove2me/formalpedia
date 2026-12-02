-- Prove2me | solution 1 for SquareMaximality.paper_spanningSubgraph_equality_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:28:12.426445+00:00
-- url     : https://prove2.me/submissions/fba8900b-9ba3-491e-a12b-868b31b1262d

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Theorems.hex_ee.hex_41.Thm_SquareMaximality_paper_spanningSubgraph_equality_iff_of_matrixTree
import Theorems.hex_72.hex_a0.Thm_SquareMaximality_labeledMultigraphCofactorInput


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G = tauRect n n ↔
      G = inducedGrid S ∧ IsLatticeSquare S n :=
  paper_spanningSubgraph_equality_iff_of_matrixTree
    labeledMultigraphCofactorInput hn S hcard G hG
end SquareMaximality
