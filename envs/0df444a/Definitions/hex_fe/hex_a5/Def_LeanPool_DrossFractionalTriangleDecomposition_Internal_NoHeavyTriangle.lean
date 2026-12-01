-- Prove2me | Definitions.hex_fe.hex_a5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_NoHeavyTriangle
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_NoHeavyTriangle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:31:10.008254+00:00
-- url     : https://prove2.me/theorems/fea53275-cda0-56e5-9c20-12a9e97fcd60
-- title:
--   No Heavy Triangle
-- statement:
--   Definitions and structural lemmas for No Heavy Triangle, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/NoHeavyTriangle.lean

module
public import Definitions.hex_2e.hex_7a.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_EdgeCountBound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


