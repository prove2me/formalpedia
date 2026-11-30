-- Prove2me | Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
-- name    : NRR_EMP_VariableBody_CellAreaContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:30:41.155169+00:00
-- url     : https://prove2.me/theorems/c8944fa9-9398-5b02-a68a-21dbc2299ec9
-- title:
--   Cell Area Continuity
-- statement:
--   Definitions and structural lemmas for Cell Area Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
import Theorems.hex_f2.hex_23.Thm_NRR_Config_topology_eq_induced

set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
namespace NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
instance instFirstCountableTopologyConfig (n : ℕ) : FirstCountableTopology (Config n) :=
  (show Topology.IsInducing (Config.pts (n := n)) by
      rw [Topology.isInducing_iff]; exact Config.topology_eq_induced n).firstCountableTopology
end NRR.EMP.VariableBody


