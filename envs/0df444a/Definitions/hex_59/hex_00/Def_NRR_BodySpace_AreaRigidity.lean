-- Prove2me | Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
-- name    : NRR_BodySpace_AreaRigidity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:58:24.913163+00:00
-- url     : https://prove2.me/theorems/590045e1-6563-4592-aed1-7936ad86e397
-- title:
--   Area Rigidity
-- statement:
--   Definitions and structural lemmas for Area Rigidity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaRigidity.lean

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open MeasureTheory Metric
open NRR.Geometry
namespace NRR
namespace ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
end ConvexSubbody
end NRR


