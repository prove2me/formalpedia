-- Prove2me | Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
-- name    : NRR_PrimeModel_BoundaryOrthants
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:14:49.625046+00:00
-- url     : https://prove2.me/theorems/090497ed-0faf-50c1-9f72-4cf069fb0f95
-- title:
--   Boundary Orthants
-- statement:
--   Definitions and structural lemmas for Boundary Orthants, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
set_option autoImplicit true
namespace NRR
open Geometry
variable {p : ℕ}
def negativeOrthant (p : ℕ) : Set (Fin p → ℝ) :=
  {v | ∀ i, v i < 0}
def positiveOrthant (p : ℕ) : Set (Fin p → ℝ) :=
  {v | ∀ i, 0 < v i}
variable {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace PrimeConfigurationModel
def leftBoundary
    (M : PrimeConfigurationModel hp)
    (K : Geometry.ConvexBody Plane) (A : ℝ) :
    Set ((BodySpace K A × M.Point) × SignedInterval) :=
  {z | z.2 = SignedInterval.left}
def rightBoundary
    (M : PrimeConfigurationModel hp)
    (K : Geometry.ConvexBody Plane) (A : ℝ) :
    Set ((BodySpace K A × M.Point) × SignedInterval) :=
  {z | z.2 = SignedInterval.right}
end PrimeConfigurationModel
end NRR


