-- Prove2me | Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
-- name    : NRR_EMP_VariableBody_CanonicalCellContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:46:09.135439+00:00
-- url     : https://prove2.me/theorems/5c0a6577-2871-428d-bdd9-ec9b41217951
-- title:
--   Canonical Cell Continuity
-- statement:
--   Definitions and structural lemmas for Canonical Cell Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellContinuity.lean

import Definitions.hex_b3.hex_89.Def_NRR_EMP_VariableBody_CanonicalCellGraph
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
namespace NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
def CanonicalCellGraph
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (i : Fin n) :
    Set ((BodySpace K A × X) × ConvexSubbody K) :=
  {z | z.2 = canonicalCell sites hA hn z.1 i}
end NRR.EMP.VariableBody


