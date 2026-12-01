-- Prove2me | Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:27:15.653007+00:00
-- url     : https://prove2.me/theorems/d12c79ea-8004-561f-a8ae-0f9d1115e519
-- title:
--   Cut Density
-- statement:
--   Definitions and structural lemmas for Cut Density, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean

module
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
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


