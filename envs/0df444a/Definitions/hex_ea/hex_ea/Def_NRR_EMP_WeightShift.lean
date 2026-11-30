-- Prove2me | Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
-- name    : NRR_EMP_WeightShift
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:05:19.507142+00:00
-- url     : https://prove2.me/theorems/eaea4cbc-95a7-44e0-987e-125f4e1c3d10
-- title:
--   Weight Shift
-- statement:
--   Definitions and structural lemmas for Weight Shift, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
namespace NRR
variable {n : ℕ}
namespace EMP
def addConstWeight (w : Fin n → ℝ) (c : ℝ) : Fin n → ℝ :=
  fun i => w i + c
end EMP
namespace PowerDiagram
end PowerDiagram
namespace EMP
end EMP
end NRR


