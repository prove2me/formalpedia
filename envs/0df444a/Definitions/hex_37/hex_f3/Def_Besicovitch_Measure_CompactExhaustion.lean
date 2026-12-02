-- Prove2me | Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
-- name    : Besicovitch_Measure_CompactExhaustion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:10:19.200942+00:00
-- url     : https://prove2.me/theorems/37f32b83-5f91-5bbb-b33a-b5cd2c0dd2b9
-- title:
--   Compact Exhaustion
-- statement:
--   Definitions and structural lemmas for Compact Exhaustion, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/CompactExhaustion.lean

module
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace Besicovitch
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [T2Space X]
end Besicovitch


