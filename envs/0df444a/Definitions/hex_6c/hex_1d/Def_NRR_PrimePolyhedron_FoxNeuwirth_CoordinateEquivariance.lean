-- Prove2me | Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:09:44.480947+00:00
-- url     : https://prove2.me/theorems/6c1db815-6926-5b5d-bde7-9b1c3f4c663d
-- title:
--   Coordinate Equivariance
-- statement:
--   Definitions and structural lemmas for Coordinate Equivariance, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CoordinateEquivariance.lean

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
set_option autoImplicit true
namespace NRR
namespace FoxNeuwirthOrderComplex
variable {p : Nat}
def IsEquivariantCoordinateMap
    (hp : Nat.Prime p)
    (F : RefinedAffineMap.ContinuousCoordinateMap p) : Prop :=
  ∀ (g : PrimeSymmetry hp) (x : Realization p), F (g • x) = g • F x
end FoxNeuwirthOrderComplex
end NRR


