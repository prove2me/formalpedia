-- Prove2me | Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:28:53.196711+00:00
-- url     : https://prove2.me/theorems/245e521b-ae74-5af0-8ba9-232434adb708
-- title:
--   Exact Flow
-- statement:
--   Definitions and structural lemmas for Exact Flow, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactFlow.lean

module
public import Definitions.hex_08.hex_03.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactCutBound
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


