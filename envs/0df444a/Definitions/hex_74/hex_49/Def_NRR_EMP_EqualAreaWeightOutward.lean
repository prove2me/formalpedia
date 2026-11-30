-- Prove2me | Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
-- name    : NRR_EMP_EqualAreaWeightOutward
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:47:42.305493+00:00
-- url     : https://prove2.me/theorems/744966b3-a5a4-5b5d-bebe-ca4f8ea3d335
-- title:
--   Equal Area Weight Outward
-- statement:
--   Definitions and structural lemmas for Equal Area Weight Outward, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry MeasureTheory
namespace NRR
namespace EMP
variable {n : Nat}
noncomputable def finiteSiteRadius (s : Fin n → Plane) : Real :=
  ∑ i, ‖s i‖
noncomputable def powerGapBound
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) : Real :=
  (VariableBody.parentRadius K + finiteSiteRadius s) ^ 2
noncomputable def deviationPairing
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → Real) : Real :=
  ∑ i, w i * EMP.areaDeviation K s w i
end EMP
end NRR


