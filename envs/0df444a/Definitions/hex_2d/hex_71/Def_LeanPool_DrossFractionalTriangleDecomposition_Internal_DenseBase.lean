-- Prove2me | Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:29:16.62051+00:00
-- url     : https://prove2.me/theorems/2d718a36-5c14-55f1-97c0-6dce2fdf1c87
-- title:
--   Dense Base
-- statement:
--   Definitions and structural lemmas for Dense Base, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DenseBase.lean

module
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
public import Mathlib.Tactic.Positivity
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


