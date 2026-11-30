-- Prove2me | Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
-- name    : NRR_PrimeModel_ChildEquivariance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:13:35.309364+00:00
-- url     : https://prove2.me/theorems/a202799e-695e-5bad-920a-58654bc35819
-- title:
--   Child Equivariance
-- statement:
--   Definitions and structural lemmas for Child Equivariance, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildEquivariance.lean

import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
namespace NRR
open Geometry
variable {n p : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable {hp : Nat.Prime p}
end NRR


