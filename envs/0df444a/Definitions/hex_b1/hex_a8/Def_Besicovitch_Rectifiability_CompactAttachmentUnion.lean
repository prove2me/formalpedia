-- Prove2me | Definitions.hex_b1.hex_a8.Def_Besicovitch_Rectifiability_CompactAttachmentUnion
-- name    : Besicovitch_Rectifiability_CompactAttachmentUnion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:07:44.161733+00:00
-- url     : https://prove2.me/theorems/b1a8c7b1-8933-5154-a88f-50e8b5447479
-- title:
--   Compact Attachment Union
-- statement:
--   Definitions and structural lemmas for Compact Attachment Union, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/CompactAttachmentUnion.lean

module
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology Set
open scoped ENNReal Topology
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def compactAttachmentUnion (F : Set E)
    (chosen : Set (Set E)) : Set E :=
  F ∪ ⋃ V : chosen, convexAttachment F (V : Set E)
end Besicovitch


