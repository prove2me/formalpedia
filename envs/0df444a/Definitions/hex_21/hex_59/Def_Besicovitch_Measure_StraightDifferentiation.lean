-- Prove2me | Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
-- name    : Besicovitch_Measure_StraightDifferentiation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:08:54.403982+00:00
-- url     : https://prove2.me/theorems/2159354a-6613-57d0-9b82-34539cf07a77
-- title:
--   Straight Differentiation
-- statement:
--   Definitions and structural lemmas for Straight Differentiation, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/StraightDifferentiation.lean

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Regular
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
namespace Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable [SecondCountableTopology X]
variable [BorelSpace X]
end Besicovitch


