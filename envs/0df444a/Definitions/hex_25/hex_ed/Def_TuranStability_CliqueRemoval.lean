-- Prove2me | Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
-- name    : TuranStability_CliqueRemoval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T11:04:33.197499+00:00
-- url     : https://prove2.me/theorems/25eddae2-d64b-505e-8b2a-6c847c9e5b70
-- title:
--   Clique Removal
-- statement:
--   Definitions and structural lemmas for Clique Removal, from Juan Pablo Traverso Gianini (jtraverso/turan-stability; see pinned Apache-2.0 LICENSE and source headers)'s pinned Furedi's stability theorem and the Erdos-Simonovits stability theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}
end CliqueRemoval


