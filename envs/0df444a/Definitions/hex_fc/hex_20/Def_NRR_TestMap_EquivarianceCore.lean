-- Prove2me | Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
-- name    : NRR_TestMap_EquivarianceCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:34:02.040043+00:00
-- url     : https://prove2.me/theorems/fc2078bc-c3be-52ff-9ccb-236c7bddaa78
-- title:
--   Equivariance Core
-- statement:
--   Definitions and structural lemmas for Equivariance Core, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean

import Mathlib
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
end NRR


