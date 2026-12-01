-- Prove2me | Definitions.hex_be.hex_aa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:25:25.750673+00:00
-- url     : https://prove2.me/theorems/beaaac6b-222e-590c-acff-80803450a91b
-- title:
--   Cancellation
-- statement:
--   Definitions and structural lemmas for Cancellation, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/Cancellation.lean

module
public import Definitions.hex_b3.hex_bd.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CancellationConfigs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


