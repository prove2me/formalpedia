-- Prove2me | Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
-- name    : NRR_EMP_NormalizedWeights
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:23:50.830955+00:00
-- url     : https://prove2.me/theorems/d9198660-55e0-52ed-bcc0-29796c105c38
-- title:
--   Normalized Weights
-- statement:
--   Definitions and structural lemmas for Normalized Weights, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeights.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
import Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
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
namespace EMP
def NormalizedEqualAreaWeight
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) :=
  {w : Fin n → ℝ // EMP.IsEqualAreaWeight K s w ∧ EMP.WeightNormalized w}
end EMP
end NRR


