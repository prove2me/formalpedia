-- Prove2me | Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
-- name    : SquareMaximality_Boundary_SpectralBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:44:42.644851+00:00
-- url     : https://prove2.me/theorems/144ecbe9-fe0a-5ec7-919c-a8c9bf838adf
-- title:
--   Spectral Bound
-- statement:
--   Definitions and structural lemmas for Spectral Bound, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
namespace SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators
def horizontalWeight (R : ℕ) (z : LatticePoint) : ℝ :=
  ((z.1 : ℝ) + 1) * ((R : ℝ) - (z.1 : ℝ))
def directionWeight (R : ℕ) (z : LatticePoint) : Step → ℝ
  | .east => ((z.1 : ℝ) + 2) * ((R : ℝ) - (z.1 : ℝ) - 1)
  | .west => (z.1 : ℝ) * ((R : ℝ) - (z.1 : ℝ) + 1)
  | .north => horizontalWeight R z
  | .south => horizontalWeight R z
noncomputable def latticeStep (z w : LatticePoint) : Step :=
  by
    classical
    exact if h : faceLattice.Adj z w then stepOfAdjacent z w h else .east
noncomputable def weightedAdjacency (R : ℕ) (U : Finset LatticePoint) :
    Matrix {p // p ∈ U} {p // p ∈ U} ℝ :=
  fun z w => (faceGraph U).adjMatrix ℝ z w *
    horizontalWeight R w.1 / horizontalWeight R z.1
end SpectralBound
end Boundary
end SquareMaximality


