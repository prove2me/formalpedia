-- Prove2me | Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
-- name    : SquareMaximality_Boundary_DeterminantReduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:40:10.7432+00:00
-- url     : https://prove2.me/theorems/7a37f7ac-7d53-5efb-a7bc-560ce78a235e
-- title:
--   Determinant Reduction
-- statement:
--   Definitions and structural lemmas for Determinant Reduction, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantReduction.lean

import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open ClosedWalk
noncomputable def evenClosedWordTerm (a : ℕ) : ℝ :=
  (closedWordCount (2 * (a + 1)) : ℝ) /
    ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))
noncomputable def evenHorizontalSpanTerm (a : ℕ) : ℝ :=
  ((∑ omega ∈ closedWords (2 * (a + 1)), (spanX omega + 1) : ℕ) : ℝ) /
    ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))
noncomputable def evenVerticalSpanTerm (a : ℕ) : ℝ :=
  ((∑ omega ∈ closedWords (2 * (a + 1)), (spanY omega + 1) : ℕ) : ℝ) /
    ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))
noncomputable def evenPlacementTerm
    (R S : ℕ) (V : Finset LatticePoint) (a : ℕ) : ℝ :=
  (closedPlacementCount R S V (2 * (a + 1)) : ℝ) /
    ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))
structure BoundaryDeterminantSeriesInputs
    (κ : ℝ) (R S : ℕ) (A : Finset Point) : Prop where
  logRatio :
    Real.log (tauRect (R + 1) (S + 1) : ℝ) -
        Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          canonicalBoundary R S A) : ℝ) =
      (markedFaces R S
          (boundaryVacancies R S (encodedVacancies R S A))).card * Real.log 4 -
        ∑' a : ℕ, evenPlacementTerm R S
          (boundaryVacancies R S (encodedVacancies R S A)) a
  walkEntropy :
    HasSum evenClosedWordTerm (Real.log 4 - κ)
namespace BoundaryDeterminantSeriesInputs
variable {κ : ℝ} {R S : ℕ} {A : Finset Point}
end BoundaryDeterminantSeriesInputs
end Boundary
end SquareMaximality


