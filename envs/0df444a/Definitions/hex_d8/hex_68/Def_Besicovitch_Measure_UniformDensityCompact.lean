-- Prove2me | Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact
-- name    : Besicovitch_Measure_UniformDensityCompact
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:10:53.695944+00:00
-- url     : https://prove2.me/theorems/d86870a3-9254-5de3-95cb-8caa740946cb
-- title:
--   Uniform Density Compact
-- statement:
--   Definitions and structural lemmas for Uniform Density Compact, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
namespace Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable [BorelSpace X]
variable [SecondCountableTopology X]
variable [CompleteSpace X]
end Besicovitch


