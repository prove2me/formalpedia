-- Prove2me | Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
-- name    : Besicovitch_Geometry_ConvexEnlargement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:03:47.984016+00:00
-- url     : https://prove2.me/theorems/c914d9e2-dc9f-5bdb-b01c-88249bc1391f
-- title:
--   Convex Enlargement
-- statement:
--   Definitions and structural lemmas for Convex Enlargement, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology Set
namespace Besicovitch
section Thickening
variable {X : Type*} [PseudoMetricSpace X]
def diameterThickening (p : ℝ) (s : Set X) : Set X :=
  Metric.thickening (p * Metric.diam s) s
end Thickening
section ConvexHull
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def openConvexHull (s : Set E) : Set E :=
  interior (convexHull ℝ s)
end ConvexHull
end Besicovitch


