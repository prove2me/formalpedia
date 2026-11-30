-- Prove2me | Definitions.hex_ce.hex_95.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:19:12.819335+00:00
-- url     : https://prove2.me/theorems/ce950fd7-0121-5634-8e1a-9280dee424e1
-- title:
--   Sphere Suspension Tower From MV
-- statement:
--   Definitions and structural lemmas for Sphere Suspension Tower From MV, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereSuspensionTowerFromMV.lean

import Definitions.hex_c0.hex_d9.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereHomologyS1BaseMV
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
set_option autoImplicit true
open CategoryTheory
noncomputable section
namespace SphereOddDegree
def sphereSuspensionTower_from_MV : SphereSuspensionTower where
  base := sphereTopHomologyIso_one
  step := fun n hn => sphereTopHomology_step_MV n hn
def sphereSuspensionTower_unconditional : SphereSuspensionTower :=
  sphereSuspensionTower_from_MV
def branch1_sphereSuspensionTower : SphereSuspensionTower :=
  sphereSuspensionTower_from_MV
def sphereOrientationPos_from_MV : SphereOrientationPos :=
  sphereSuspensionTower_from_MV.orientation
end SphereOddDegree


