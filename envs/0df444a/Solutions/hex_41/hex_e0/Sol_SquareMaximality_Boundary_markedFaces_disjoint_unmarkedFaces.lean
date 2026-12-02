-- Prove2me | solution 1 for SquareMaximality.Boundary.markedFaces_disjoint_unmarkedFaces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:26:10.864146+00:00
-- url     : https://prove2.me/submissions/4a960eff-71c9-46df-9e0f-7e07f01d8efd

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) :
    Disjoint (markedFaces R S V) (unmarkedFaces R S V) := by
  exact Finset.disjoint_sdiff
end SquareMaximality.Boundary
