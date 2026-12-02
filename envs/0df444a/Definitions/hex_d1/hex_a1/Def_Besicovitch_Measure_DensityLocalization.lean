-- Prove2me | Definitions.hex_d1.hex_a1.Def_Besicovitch_Measure_DensityLocalization
-- name    : Besicovitch_Measure_DensityLocalization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:10:11.179724+00:00
-- url     : https://prove2.me/theorems/d1a17460-df6e-57d7-889e-e014a4ecfae6
-- title:
--   Density Localization
-- statement:
--   Definitions and structural lemmas for Density Localization, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityLocalization.lean

module
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
public import Definitions.hex_f0.hex_19.Def_Besicovitch_Rectifiability_Straight
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
namespace Besicovitch
section Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
end Metric
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
end Besicovitch


