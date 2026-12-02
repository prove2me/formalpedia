-- Prove2me | Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
-- name    : SquareMaximality_Paper
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T15:25:07.27692+00:00
-- url     : https://prove2.me/theorems/4e1d04a7-932e-5a7a-b597-1507a2dc6c42
-- title:
--   Paper
-- statement:
--   Definitions and structural lemmas for Paper, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Theorems.hex_cc.hex_db.Thm_SquareMaximality_Boundary_canonicalHullInputs_of_matrixTree
import Theorems.hex_c7.hex_64.Thm_SquareMaximality_Boundary_canonicalHullInputs_of_matrixTree_and_deletion
import Theorems.hex_c5.hex_02.Thm_SquareMaximality_Rectangle_Entropy_kernelIntegral_eq_squareLatticeEntropy
import Theorems.hex_ce.hex_2e.Thm_SquareMaximality_Rectangle_SharpTrapezoid_sharpTrapezoidFormula
import Theorems.hex_59.hex_f5.Thm_SquareMaximality_Rectangle_Spectral_rectangularSpectralCofactor
import Theorems.hex_72.hex_a0.Thm_SquareMaximality_labeledMultigraphCofactorInput
import Theorems.hex_e0.hex_ab.Thm_SquareMaximality_rectangleCofactorInput_of_labeledMatrixTree

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
noncomputable def stagedEqualityInputs_of_matrixTree_and_deletion
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (hDeletion : Boundary.CanonicalVacancyDeletionInput) :
    StagedEqualityInputs squareLatticeEntropy := by
  let hRectangle := rectangleCofactorInput_of_labeledMatrixTree hMatrixTree
  exact
    { rectangle :=
        Rectangle.Trapezoid.DeterminantalInputs.toSquareLatticeEntropyInputs
          (Rectangle.ProductInputs.determinantalInputs hRectangle
            (Rectangle.Spectral.rectangularSpectralCofactor hRectangle))
          Rectangle.Entropy.kernelIntegral_eq_squareLatticeEntropy
          Rectangle.SharpTrapezoid.sharpTrapezoidFormula
      hull := Boundary.canonicalHullInputs_of_matrixTree_and_deletion
        hMatrixTree hDeletion }
noncomputable def stagedEqualityInputs_of_matrixTree
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    StagedEqualityInputs squareLatticeEntropy := by
  let hRectangle := rectangleCofactorInput_of_labeledMatrixTree hMatrixTree
  exact
    { rectangle :=
        Rectangle.Trapezoid.DeterminantalInputs.toSquareLatticeEntropyInputs
          (Rectangle.ProductInputs.determinantalInputs hRectangle
            (Rectangle.Spectral.rectangularSpectralCofactor hRectangle))
          Rectangle.Entropy.kernelIntegral_eq_squareLatticeEntropy
          Rectangle.SharpTrapezoid.sharpTrapezoidFormula
      hull := Boundary.canonicalHullInputs_of_matrixTree hMatrixTree }
noncomputable def fullyFormalizedStagedEqualityInputs :
    StagedEqualityInputs squareLatticeEntropy :=
  stagedEqualityInputs_of_matrixTree labeledMultigraphCofactorInput
end SquareMaximality


