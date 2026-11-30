-- Prove2me | Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
-- name    : NRR_EMP_EqualAreaWeightsUniqueness
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:20:22.10983+00:00
-- url     : https://prove2.me/theorems/c01b8a23-4622-5897-86a0-065e681b350e
-- title:
--   Equal Area Weights Uniqueness
-- statement:
--   Definitions and structural lemmas for Equal Area Weights Uniqueness, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsUniqueness.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Definitions.hex_de.hex_91.Def_NRR_EMP_EqualAreaWeightMaxUnion
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
end NRR


