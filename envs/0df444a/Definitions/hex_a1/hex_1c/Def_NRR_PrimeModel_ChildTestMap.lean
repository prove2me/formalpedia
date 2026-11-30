-- Prove2me | Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
-- name    : NRR_PrimeModel_ChildTestMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:14:13.270992+00:00
-- url     : https://prove2.me/theorems/a11c29ce-d3eb-5ce8-9b36-fdbae3c4443f
-- title:
--   Child Test Map
-- statement:
--   Definitions and structural lemmas for Child Test Map, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
set_option autoImplicit true
namespace NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace PrimeConfigurationModel
noncomputable def childTestMap
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    ((BodySpace K A × M.Point) × SignedInterval) → (Fin p → ℝ) :=
  fun z i => φ.eval
    (EMP.VariableBody.child M.sites hA hp.pos z.1 i) z.2
def allChildrenZeroSet
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Set ((BodySpace K A × M.Point) × SignedInterval) :=
  {z | M.childTestMap hA φ z = 0}
end PrimeConfigurationModel
end NRR


