-- Prove2me | Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
-- name    : NRR_PrimeRefinement_ProjectedZeroSet
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:15:14.888971+00:00
-- url     : https://prove2.me/theorems/3d073bbe-f0a3-5d5e-9b5c-224b07d13790
-- title:
--   Projected Zero Set
-- statement:
--   Definitions and structural lemmas for Projected Zero Set, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/ProjectedZeroSet.lean

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
set_option autoImplicit true
namespace NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace PrimeConfigurationModel
def projectedAllChildrenZeroSet
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Set (BodySpace K A × SignedInterval) :=
  {z | ∃ x : M.Point, ((z.1, x), z.2) ∈ M.allChildrenZeroSet hA φ}
end PrimeConfigurationModel
end NRR


