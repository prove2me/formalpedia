-- Prove2me | Definitions.hex_2e.hex_c8.Def_Besicovitch_Rectifiability_ComponentDiameter
-- name    : Besicovitch_Rectifiability_ComponentDiameter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:08:15.07743+00:00
-- url     : https://prove2.me/theorems/2ec87cab-d41b-5a5f-8d8d-fd9519247b13
-- title:
--   Component Diameter
-- statement:
--   Definitions and structural lemmas for Component Diameter, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ComponentDiameter.lean

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_b1.hex_a8.Def_Besicovitch_Rectifiability_CompactAttachmentUnion
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def localAttachmentComponent (F : Set E)
    (chosen : Set (Set E))
    (z : E) (rho : ℝ) : Set E :=
  connectedComponentIn
    (compactAttachmentUnion F chosen ∩ Metric.closedBall z rho) z
end Besicovitch


