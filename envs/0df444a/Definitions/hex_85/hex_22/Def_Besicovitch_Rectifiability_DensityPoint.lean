-- Prove2me | Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
-- name    : Besicovitch_Rectifiability_DensityPoint
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:09:22.61154+00:00
-- url     : https://prove2.me/theorems/8522da00-4e04-5773-aea5-56bf24ae478a
-- title:
--   Density Point
-- statement:
--   Definitions and structural lemmas for Density Point, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/DensityPoint.lean

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
namespace Besicovitch
section Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
end Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
end Besicovitch


