-- Prove2me | Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
-- name    : Besicovitch_Rectifiability_ConvexAttachment
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:07:12.535158+00:00
-- url     : https://prove2.me/theorems/2b7a1847-75c0-5a6b-9db2-19c7b5416019
-- title:
--   Convex Attachment
-- statement:
--   Definitions and structural lemmas for Convex Attachment, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology Set
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def convexAttachment (F V : Set E) : Set E :=
  closure (convexHull ℝ (F ∩ diameterThickening 2 V))
end Besicovitch


