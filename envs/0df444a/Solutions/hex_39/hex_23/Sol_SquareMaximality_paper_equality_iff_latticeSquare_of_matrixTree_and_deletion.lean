-- Prove2me | solution 1 for SquareMaximality.paper_equality_iff_latticeSquare_of_matrixTree_and_deletion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:26:31.604974+00:00
-- url     : https://prove2.me/submissions/e85431cc-3033-44ed-8508-8831f5003981

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Theorems.hex_8c.hex_4e.Thm_SquareMaximality_PaperStagedInputs_equality_iff_latticeSquare
import Theorems.hex_f6.hex_5a.Thm_SquareMaximality_StagedEqualityInputs_equality_iff_latticeSquare


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (hDeletion : Boundary.CanonicalVacancyDeletionInput)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n :=
  StagedEqualityInputs.equality_iff_latticeSquare
    (stagedEqualityInputs_of_matrixTree_and_deletion hMatrixTree hDeletion)
    hn S hcard
end SquareMaximality
