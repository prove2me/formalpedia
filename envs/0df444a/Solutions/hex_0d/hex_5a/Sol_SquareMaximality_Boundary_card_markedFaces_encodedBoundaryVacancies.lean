-- Prove2me | solution 1 for SquareMaximality.Boundary.card_markedFaces_encodedBoundaryVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:21:50.263168+00:00
-- url     : https://prove2.me/submissions/279edc01-dc29-46b6-b3b1-40e743588846

import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Theorems.hex_1d.hex_44.Thm_SquareMaximality_Boundary_card_markedFaces_encodedBoundaryVacancies_of_cellulation


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Multigraph
open Windows
noncomputable section
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected) :
    (markedFaces R S
      (boundaryVacancies R S (encodedVacancies R S A))).card =
      (boundaryVacancies R S (encodedVacancies R S A)).card +
        horizontalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) +
        verticalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) :=
  card_markedFaces_encodedBoundaryVacancies_of_cellulation hHull hconn
    (gridCellulationCertificate_encodedBoundaryVacancies hHull hconn)
end SquareMaximality.Boundary
