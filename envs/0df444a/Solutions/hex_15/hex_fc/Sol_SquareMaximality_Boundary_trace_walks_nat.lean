-- Prove2me | solution 1 for SquareMaximality.Boundary.trace_walks_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:52:21.306165+00:00
-- url     : https://prove2.me/submissions/31adbc11-c895-445c-b0b4-b9f7205daa30

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Theorems.hex_de.hex_60.Thm_SquareMaximality_Boundary_closedFaceWalkCount_sub_unmarked_eq_closedPlacementCount
import Theorems.hex_ab.hex_f7.Thm_SquareMaximality_Boundary_trace_adjMatrix_pow_eq_closedFaceWalkCount


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    Matrix.trace ((faceGraph (faceIndices R S)).adjMatrix ℕ ^ n) -
      Matrix.trace ((faceGraph (unmarkedFaces R S V)).adjMatrix ℕ ^ n) =
        closedPlacementCount R S V n := by
  rw [trace_adjMatrix_pow_eq_closedFaceWalkCount,
    trace_adjMatrix_pow_eq_closedFaceWalkCount]
  exact closedFaceWalkCount_sub_unmarked_eq_closedPlacementCount R S V n
end SquareMaximality.Boundary
