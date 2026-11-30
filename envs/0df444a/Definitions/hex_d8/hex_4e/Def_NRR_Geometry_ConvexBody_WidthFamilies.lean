-- Prove2me | Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
-- name    : NRR_Geometry_ConvexBody_WidthFamilies
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:52:19.132059+00:00
-- url     : https://prove2.me/theorems/d84e8db2-8b58-52b1-bb53-ee93698ed285
-- title:
--   Width Families
-- statement:
--   Definitions and structural lemmas for Width Families, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]
def WidthContinuousFamily (K : α → ConvexBody E) : Prop :=
  Continuous fun p : α × E => widthFunction (K p.1) p.2
end ConvexBody
end NRR.Geometry


