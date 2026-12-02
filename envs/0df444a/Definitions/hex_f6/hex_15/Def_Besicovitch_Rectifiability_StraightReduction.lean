-- Prove2me | Definitions.hex_f6.hex_15.Def_Besicovitch_Rectifiability_StraightReduction
-- name    : Besicovitch_Rectifiability_StraightReduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:10:41.139352+00:00
-- url     : https://prove2.me/theorems/f615e933-ce09-5297-8ff5-e67ab7b178a6
-- title:
--   Straight Reduction
-- statement:
--   Definitions and structural lemmas for Straight Reduction, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/StraightReduction.lean

module
public import Definitions.hex_d1.hex_a1.Def_Besicovitch_Measure_DensityLocalization
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
namespace Besicovitch
variable {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
  [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
end Besicovitch


