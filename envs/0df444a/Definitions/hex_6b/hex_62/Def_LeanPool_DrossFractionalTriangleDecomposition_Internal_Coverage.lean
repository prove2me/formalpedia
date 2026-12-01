-- Prove2me | Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:26:03.032142+00:00
-- url     : https://prove2.me/theorems/6b62152a-faaa-5764-b1a7-4f7dad386bca
-- title:
--   Coverage
-- statement:
--   Definitions and structural lemmas for Coverage, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/Coverage.lean

module
public import Definitions.hex_be.hex_aa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
public import Definitions.hex_a5.hex_e3.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TransferBound
public import Mathlib.Tactic.Ring
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


