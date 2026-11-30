-- Prove2me | Definitions.hex_b3.hex_89.Def_NRR_EMP_VariableBody_CanonicalCellGraph
-- name    : NRR_EMP_VariableBody_CanonicalCellGraph
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:43:21.531749+00:00
-- url     : https://prove2.me/theorems/b389a31f-accc-50ee-aff0-d6fd24905b4a
-- title:
--   Canonical Cell Graph
-- statement:
--   Definitions and structural lemmas for Canonical Cell Graph, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellGraph.lean

import Definitions.hex_b9.hex_b9.Def_NRR_EMP_VariableBody_CanonicalCell
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open Filter Topology
namespace NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
def CanonicalCellLowerGraph
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (i : Fin n) :
    Set ((BodySpace K A × X) × ConvexSubbody K) :=
  {z | (z.2.body : Set Plane) ⊆
       (canonicalCell sites hA hn z.1 i).body}
end NRR.EMP.VariableBody


