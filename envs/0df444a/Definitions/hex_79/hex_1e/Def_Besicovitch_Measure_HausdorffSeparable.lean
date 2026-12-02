-- Prove2me | Definitions.hex_79.hex_1e.Def_Besicovitch_Measure_HausdorffSeparable
-- name    : Besicovitch_Measure_HausdorffSeparable
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:12:24.738188+00:00
-- url     : https://prove2.me/theorems/791ed0b2-5dcd-5eef-914d-10775f2c2b75
-- title:
--   Hausdorff Separable
-- statement:
--   Definitions and structural lemmas for Hausdorff Separable, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/HausdorffSeparable.lean

module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory
namespace Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
end Besicovitch


