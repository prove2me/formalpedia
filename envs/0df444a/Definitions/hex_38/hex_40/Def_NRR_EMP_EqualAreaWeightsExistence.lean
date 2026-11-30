-- Prove2me | Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
-- name    : NRR_EMP_EqualAreaWeightsExistence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:23:18.772659+00:00
-- url     : https://prove2.me/theorems/38405070-745e-5777-a944-0a743dac1e33
-- title:
--   Equal Area Weights Existence
-- statement:
--   Definitions and structural lemmas for Equal Area Weights Existence, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsExistence.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_7a.hex_34.Def_NRR_EMP_OptimalTransportCore
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
end NRR


