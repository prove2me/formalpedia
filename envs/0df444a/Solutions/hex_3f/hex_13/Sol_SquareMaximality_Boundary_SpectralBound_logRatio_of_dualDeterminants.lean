-- Prove2me | solution 1 for SquareMaximality.Boundary.SpectralBound.logRatio_of_dualDeterminants
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:56:46.565455+00:00
-- url     : https://prove2.me/submissions/f65fe64b-c8ff-4c98-b84f-e50c447c374b

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Theorems.hex_10.hex_80.Thm_SquareMaximality_Boundary_SpectralBound_faceIndices_spectralBound
import Theorems.hex_3f.hex_bd.Thm_SquareMaximality_Boundary_SpectralBound_unmarkedFaces_spectralBound
import Theorems.hex_1b.hex_52.Thm_SquareMaximality_Boundary_DeterminantSeries_logRatio_of_dualDeterminants


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators
namespace SquareMaximality.Boundary.SpectralBound
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    (d : DeterminantSeries.BoundaryDualDeterminantIdentities R S A) :
    Real.log (tauRect (R + 1) (S + 1) : ℝ) -
        Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          canonicalBoundary R S A) : ℝ) =
      (markedFaces R S
          (boundaryVacancies R S (encodedVacancies R S A))).card *
          Real.log 4 -
        ∑' a : ℕ, evenPlacementTerm R S
          (boundaryVacancies R S (encodedVacancies R S A)) a := by
  exact DeterminantSeries.logRatio_of_dualDeterminants d
    (faceIndices_spectralBound R S)
    (unmarkedFaces_spectralBound R S
      (boundaryVacancies R S (encodedVacancies R S A)))
end SquareMaximality.Boundary.SpectralBound
