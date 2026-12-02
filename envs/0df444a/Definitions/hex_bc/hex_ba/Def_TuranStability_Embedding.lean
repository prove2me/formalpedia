-- Prove2me | Definitions.hex_bc.hex_ba.Def_TuranStability_Embedding
-- name    : TuranStability_Embedding
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T10:47:16.029872+00:00
-- url     : https://prove2.me/theorems/bcba68fe-466a-5a48-99d4-757e44b6abff
-- title:
--   Embedding
-- statement:
--   Definitions and structural lemmas for Embedding, from Juan Pablo Traverso Gianini (jtraverso/turan-stability; see pinned Apache-2.0 LICENSE and source headers)'s pinned Furedi's stability theorem and the Erdos-Simonovits stability theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Embedding.lean

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace Embedding
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
end Embedding


