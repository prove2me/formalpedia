-- Prove2me | Definitions.hex_e1.hex_8d.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DeficientCutExact
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_DeficientCutExact
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:28:07.072916+00:00
-- url     : https://prove2.me/theorems/e18d2535-bea3-5f0e-b9d7-4cb7d7762836
-- title:
--   Deficient Cut Exact
-- statement:
--   Definitions and structural lemmas for Deficient Cut Exact, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DeficientCutExact.lean

module
public import Definitions.hex_60.hex_f5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactScalar
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
end LeanPool.DrossFractionalTriangleDecomposition


