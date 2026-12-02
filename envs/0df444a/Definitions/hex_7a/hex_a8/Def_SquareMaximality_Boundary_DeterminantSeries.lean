-- Prove2me | Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
-- name    : SquareMaximality_Boundary_DeterminantSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:44:06.283431+00:00
-- url     : https://prove2.me/theorems/7aa8aec9-9cf5-587f-9e10-fba2d2232b0f
-- title:
--   Determinant Series
-- statement:
--   Definitions and structural lemmas for Determinant Series, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
namespace DeterminantSeries
open scoped BigOperators
noncomputable def matrixTraceTerm {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  Matrix.trace (A ^ (n + 1)) /
    (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1))
noncomputable def faceTraceTerm (U : Finset LatticePoint) (n : ℕ) : ℝ :=
  matrixTraceTerm ((faceGraph U).adjMatrix ℝ) n
def FaceAdjacencySpectralBound (U : Finset LatticePoint) : Prop :=
  let hA := (faceGraph U).isHermitian_adjMatrix ℝ
  ∀ i, |hA.eigenvalues i| < 4
noncomputable def positivePlacementTerm
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) : ℝ :=
  (closedPlacementCount R S V (n + 1) : ℝ) /
    (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1))
structure BoundaryDualDeterminantIdentities
    (R S : ℕ) (A : Finset Point) : Prop where
  rectangleDet :
    (tauRect (R + 1) (S + 1) : ℝ) =
      Matrix.det (fourIminusAdjacency (faceIndices R S))
  vacancyDet :
    (tau (rectangle 0 0 (R + 1) (S + 1) \
      canonicalBoundary R S A) : ℝ) =
      Matrix.det (fourIminusAdjacency
        (unmarkedFaces R S
          (boundaryVacancies R S (encodedVacancies R S A))))
structure RefinedBoundaryDeterminantSeriesInputs
    (R S : ℕ) (A : Finset Point) : Prop where
  dualDeterminants : BoundaryDualDeterminantIdentities R S A
  fullSpectral : FaceAdjacencySpectralBound (faceIndices R S)
  unmarkedSpectral : FaceAdjacencySpectralBound
    (unmarkedFaces R S
      (boundaryVacancies R S (encodedVacancies R S A)))
namespace RefinedBoundaryDeterminantSeriesInputs
variable {κ : ℝ} {R S : ℕ} {A : Finset Point}
end RefinedBoundaryDeterminantSeriesInputs
end DeterminantSeries
end Boundary
end SquareMaximality


