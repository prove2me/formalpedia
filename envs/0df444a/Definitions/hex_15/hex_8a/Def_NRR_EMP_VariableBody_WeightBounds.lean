-- Prove2me | Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
-- name    : NRR_EMP_VariableBody_WeightBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:29:21.689516+00:00
-- url     : https://prove2.me/theorems/158ae755-5272-5b44-a62c-caa4ac7487aa
-- title:
--   Weight Bounds
-- statement:
--   Definitions and structural lemmas for Weight Bounds, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
namespace NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
noncomputable def weightBound
    (K : Geometry.ConvexBody Plane)
    (sites : SiteFamily X n) : ℝ :=
  (parentRadius K + siteRadius sites) ^ 2
end NRR.EMP.VariableBody


