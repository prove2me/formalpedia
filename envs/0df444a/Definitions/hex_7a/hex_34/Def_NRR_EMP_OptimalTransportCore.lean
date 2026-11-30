-- Prove2me | Definitions.hex_7a.hex_34.Def_NRR_EMP_OptimalTransportCore
-- name    : NRR_EMP_OptimalTransportCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:22:49.404699+00:00
-- url     : https://prove2.me/theorems/7a34a563-29ad-55b3-93ff-629146565870
-- title:
--   Optimal Transport Core
-- statement:
--   Definitions and structural lemmas for Optimal Transport Core, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/OptimalTransportCore.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
import Definitions.hex_94.hex_15.Def_NRR_Topology_OutwardFieldZero
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
end NRR


