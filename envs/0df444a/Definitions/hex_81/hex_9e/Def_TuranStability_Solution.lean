-- Prove2me | Definitions.hex_81.hex_9e.Def_TuranStability_Solution
-- name    : TuranStability_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T11:07:48.169603+00:00
-- url     : https://prove2.me/theorems/819ef70f-e512-534f-9b80-9d3ab2763326
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Juan Pablo Traverso Gianini (jtraverso/turan-stability; see pinned Apache-2.0 LICENSE and source headers)'s pinned Furedi's stability theorem and the Erdos-Simonovits stability theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace TuranStability
section Furedi
variable {V : Type*} [Fintype V]
end Furedi
section CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
end CliqueCounting
section CliqueRemoval
end CliqueRemoval
section Embedding
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
end Embedding
section ErdosSimonovits
end ErdosSimonovits
end TuranStability


