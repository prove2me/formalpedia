-- Prove2me | solution 1 for SquareMaximality.Boundary.SpectralBound.unmarkedFaces_spectralBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:53:10.228691+00:00
-- url     : https://prove2.me/submissions/c087dfbc-bbbf-4d8e-b092-ee2cef79a6b8

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Theorems.hex_0c.hex_b5.Thm_SquareMaximality_Boundary_SpectralBound_faceAdjacencySpectralBound_of_subset

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators
namespace SquareMaximality.Boundary.SpectralBound
theorem _root_.solution (R S : ℕ)
    (V : Finset LatticePoint) :
    DeterminantSeries.FaceAdjacencySpectralBound (unmarkedFaces R S V) :=
  faceAdjacencySpectralBound_of_subset Finset.sdiff_subset
end SquareMaximality.Boundary.SpectralBound
