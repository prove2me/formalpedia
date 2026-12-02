-- Prove2me | Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
-- name    : Besicovitch_Rectifiability_BadConvexSets
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:05:22.361136+00:00
-- url     : https://prove2.me/theorems/1fbb9018-9dce-5cc7-9f4b-06eb54f46fbd
-- title:
--   Bad Convex Sets
-- statement:
--   Definitions and structural lemmas for Bad Convex Sets, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
def badConvexSets (mu : Measure E)
    (F : Set E) (alpha : ℝ) : Set (Set E) :=
  {V | IsOpen V ∧ Convex ℝ V ∧ (V ∩ F).Nonempty ∧
    ENNReal.ofReal alpha * Metric.ediam V < mu (V \ F)}
end Besicovitch


