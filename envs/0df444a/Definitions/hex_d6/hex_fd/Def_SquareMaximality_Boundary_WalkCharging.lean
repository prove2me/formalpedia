-- Prove2me | Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
-- name    : SquareMaximality_Boundary_WalkCharging
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:39:05.761141+00:00
-- url     : https://prove2.me/theorems/d6fd7119-aca3-5e4f-8e95-6c0013e87740
-- title:
--   Walk Charging
-- statement:
--   Definitions and structural lemmas for Walk Charging, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
open ClosedWalk
def walkMinX {n : ℕ} (ω : Word n) : ℤ :=
  (visitedX ω).min' (visitedX_nonempty ω)
def walkMaxX {n : ℕ} (ω : Word n) : ℤ :=
  (visitedX ω).max' (visitedX_nonempty ω)
def walkMinY {n : ℕ} (ω : Word n) : ℤ :=
  (visitedY ω).min' (visitedY_nonempty ω)
def walkMaxY {n : ℕ} (ω : Word n) : ℤ :=
  (visitedY ω).max' (visitedY_nonempty ω)
def normalizedWalkPoint {n : ℕ} (ω : Word n) (p : Point) : LatticePoint :=
  ((p.1 - walkMinX ω).toNat, (p.2 - walkMinY ω).toNat)
def normalizedPartialSums {n : ℕ} (ω : Word n) : Finset LatticePoint :=
  (partialSums ω).image (normalizedWalkPoint ω)
def placedPartialSums {n : ℕ} (ω : Word n) (x y : ℕ) : Finset LatticePoint :=
  (normalizedPartialSums ω).image fun z => (x + z.1, y + z.2)
def walkMeetingStarts {n : ℕ} (R S : ℕ) (V : Finset LatticePoint)
    (ω : Word n) : Finset (Σ _x : ℕ, ℕ) :=
  ((validWindowStarts R (spanX ω + 1)).sigma fun _ =>
      validWindowStarts S (spanY ω + 1)).filter fun z =>
    (placedPartialSums ω z.1 z.2 ∩ markedFaces R S V).Nonempty
end Boundary
end SquareMaximality


