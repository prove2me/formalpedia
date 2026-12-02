-- Prove2me | Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
-- name    : Besicovitch_Rectifiability_BadConvexThickening
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:05:54.219152+00:00
-- url     : https://prove2.me/theorems/94ab8cc7-74de-5d62-aabf-81bbcb9140d2
-- title:
--   Bad Convex Thickening
-- statement:
--   Definitions and structural lemmas for Bad Convex Thickening, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexThickening.lean

module
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
end Besicovitch


