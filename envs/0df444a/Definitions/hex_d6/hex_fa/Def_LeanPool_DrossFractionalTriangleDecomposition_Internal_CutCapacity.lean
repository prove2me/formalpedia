-- Prove2me | Definitions.hex_d6.hex_fa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutCapacity
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_CutCapacity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:26:40.896077+00:00
-- url     : https://prove2.me/theorems/d6fad20b-e9b6-563e-8e7a-de370cceeb08
-- title:
--   Cut Capacity
-- statement:
--   Definitions and structural lemmas for Cut Capacity, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutCapacity.lean

module
public import Definitions.hex_76.hex_98.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutBridges
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
@[expose] public def cutA (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    Finset (Sym2 V) := G.edgeFinset.filter (fun e => Ghat.edge e ∈ C.S)
@[expose] public def cutB (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    Finset (Sym2 V) := G.edgeFinset.filter (fun e => Ghat.edge e ∉ C.S)
end LeanPool.DrossFractionalTriangleDecomposition


