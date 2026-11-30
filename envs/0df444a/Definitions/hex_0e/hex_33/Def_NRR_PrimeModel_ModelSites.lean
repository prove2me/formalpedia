-- Prove2me | Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
-- name    : NRR_PrimeModel_ModelSites
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:12:13.841896+00:00
-- url     : https://prove2.me/theorems/0e33d342-0fec-555a-83b2-7d1ee90e125a
-- title:
--   Model Sites
-- statement:
--   Definitions and structural lemmas for Model Sites, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
set_option autoImplicit true
namespace NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace PrimeConfigurationModel
def sites (M : PrimeConfigurationModel hp) :
    EMP.VariableBody.SiteFamily M.Point p := M.toConfig
def smulBodyPoint
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp)
    (z : BodySpace K A × M.Point) : BodySpace K A × M.Point :=
  (z.1, g • z.2)
def smulBodyPointInterval
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp)
    (z : (BodySpace K A × M.Point) × SignedInterval) :
    (BodySpace K A × M.Point) × SignedInterval :=
  ((z.1.1, g • z.1.2), z.2)
end PrimeConfigurationModel
end NRR


