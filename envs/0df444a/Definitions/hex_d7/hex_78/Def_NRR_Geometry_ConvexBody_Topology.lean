-- Prove2me | Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
-- name    : NRR_Geometry_ConvexBody_Topology
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:32:40.225057+00:00
-- url     : https://prove2.me/theorems/d7782d3d-df56-4f35-8624-50b387286882
-- title:
--   Topology
-- statement:
--   Definitions and structural lemmas for Topology, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
section Topological
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
end Topological
section T2
variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℝ E]
end T2
section Metric
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
end Metric
end ConvexBody
end NRR.Geometry


