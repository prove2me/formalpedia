-- Prove2me | Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
-- name    : StabilityLib_Embedding
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:08:09.676855+00:00
-- url     : https://prove2.me/theorems/707d65c6-c993-48e4-8f1a-8cfe84a177a4
-- title:
--   Embedding
-- statement:
--   Definitions and structural lemmas for Embedding, from Juan Pablo Traverso Gianini (jtraverso/graph-removal-lemma; see pinned Apache-2.0 LICENSE and source headers)'s pinned The graph removal lemma for every fixed graph in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Embedding.lean

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace Embedding
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
end Embedding


