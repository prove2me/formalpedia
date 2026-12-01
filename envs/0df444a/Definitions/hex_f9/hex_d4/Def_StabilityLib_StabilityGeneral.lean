-- Prove2me | Definitions.hex_f9.hex_d4.Def_StabilityLib_StabilityGeneral
-- name    : StabilityLib_StabilityGeneral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T02:23:10.239835+00:00
-- url     : https://prove2.me/theorems/f9d4caf2-0ff9-5abc-ab3d-1214eab2ae97
-- title:
--   Stability General
-- statement:
--   Definitions and structural lemmas for Stability General, from Juan Pablo Traverso Gianini (jtraverso/graph-removal-lemma; see pinned Apache-2.0 LICENSE and source headers)'s pinned The graph removal lemma for every fixed graph in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/StabilityGeneral.lean

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace ErdosSimonovits
end ErdosSimonovits


