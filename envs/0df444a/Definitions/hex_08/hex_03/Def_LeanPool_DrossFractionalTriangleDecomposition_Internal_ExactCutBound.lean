-- Prove2me | Definitions.hex_08.hex_03.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactCutBound
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactCutBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:28:33.32173+00:00
-- url     : https://prove2.me/theorems/08039e7f-be65-505a-9ed0-80de783fd668
-- title:
--   Exact Cut Bound
-- statement:
--   Definitions and structural lemmas for Exact Cut Bound, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactCutBound.lean

module
public import Definitions.hex_e1.hex_8d.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DeficientCutExact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


