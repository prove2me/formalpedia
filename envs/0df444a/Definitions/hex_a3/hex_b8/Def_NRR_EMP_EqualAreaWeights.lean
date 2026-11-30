-- Prove2me | Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
-- name    : NRR_EMP_EqualAreaWeights
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:52:58.6825+00:00
-- url     : https://prove2.me/theorems/a3b8c4a2-300a-55e3-a603-540c463a1775
-- title:
--   Equal Area Weights
-- statement:
--   Definitions and structural lemmas for Equal Area Weights, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeights.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
namespace EMP
noncomputable def areaVec
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) : Fin n → ℝ :=
  NRR.PowerDiagram.areaVec K s w
def IsEqualAreaWeight
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) : Prop :=
  ∀ i, areaVec K s w i = K.area / (n : ℝ)
end EMP
end NRR


