-- Prove2me | Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:24:01.619914+00:00
-- url     : https://prove2.me/theorems/4f1012b2-847a-53c6-bd3f-48b7661ccb41
-- title:
--   Flow Saturation
-- statement:
--   Definitions and structural lemmas for Flow Saturation, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


