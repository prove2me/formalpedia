-- Prove2me | Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
-- name    : StabilityLib_CliqueRemoval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:07:50.368712+00:00
-- url     : https://prove2.me/theorems/cf86d7ae-b187-5268-8397-7d2060976512
-- title:
--   Clique Removal
-- statement:
--   Definitions and structural lemmas for Clique Removal, from Juan Pablo Traverso Gianini (jtraverso/graph-removal-lemma; see pinned Apache-2.0 LICENSE and source headers)'s pinned The graph removal lemma for every fixed graph in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}
end CliqueRemoval


