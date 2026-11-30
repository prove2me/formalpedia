-- Prove2me | Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:19:48.966258+00:00
-- url     : https://prove2.me/theorems/5374d1fa-34d2-5860-9334-1d225ad5811f
-- title:
--   Sphere Orientation Pos From MV
-- statement:
--   Definitions and structural lemmas for Sphere Orientation Pos From MV, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereOrientationPosFromMV.lean

import Definitions.hex_ce.hex_95.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
set_option autoImplicit true
noncomputable section
namespace SphereOddDegree
def sphereOrientationPos_unconditional : SphereOrientationPos :=
  sphereOrientationPos_from_MV
def sphereTopHomologyIso_unconditional (n : ℕ) (hn : 1 ≤ n) :
    SphereTopHomologyIso n :=
  sphereOrientationPos_unconditional.iso n hn
def sphereTopHomologyIso_of_pos (n : ℕ) (hn : 1 ≤ n) :
    SphereTopHomologyIso n :=
  sphereTopHomologyIso_unconditional n hn
end SphereOddDegree


