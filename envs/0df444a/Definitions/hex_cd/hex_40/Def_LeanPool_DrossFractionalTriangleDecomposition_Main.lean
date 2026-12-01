-- Prove2me | Definitions.hex_cd.hex_40.Def_LeanPool_DrossFractionalTriangleDecomposition_Main
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:32:22.220665+00:00
-- url     : https://prove2.me/theorems/cd408ef7-c283-5ffc-b4a0-18da73f735cd
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Main.lean

module
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


