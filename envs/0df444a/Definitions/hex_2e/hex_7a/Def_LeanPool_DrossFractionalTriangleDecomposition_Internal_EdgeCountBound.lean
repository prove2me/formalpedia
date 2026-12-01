-- Prove2me | Definitions.hex_2e.hex_7a.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_EdgeCountBound
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_EdgeCountBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:30:46.083681+00:00
-- url     : https://prove2.me/theorems/2e7ae96a-4a45-54c2-85d4-a6b1bc436a2e
-- title:
--   Edge Count Bound
-- statement:
--   Definitions and structural lemmas for Edge Count Bound, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/EdgeCountBound.lean

module
public import Definitions.hex_6e.hex_31.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_HighDegreeCount
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]
end LeanPool.DrossFractionalTriangleDecomposition


