-- Prove2me | solution 1 for SquareMaximality.paper_equality_iff_latticeSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:26:52.237086+00:00
-- url     : https://prove2.me/submissions/972ce563-58ee-47ba-9d1c-8e4a2c169653

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Theorems.hex_f6.hex_8b.Thm_SquareMaximality_paper_equality_iff_latticeSquare_of_matrixTree
import Theorems.hex_72.hex_a0.Thm_SquareMaximality_labeledMultigraphCofactorInput


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n :=
  paper_equality_iff_latticeSquare_of_matrixTree
    labeledMultigraphCofactorInput hn S hcard
end SquareMaximality
