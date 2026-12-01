-- Prove2me | Definitions.hex_4a.hex_50.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TriangleWeight
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_TriangleWeight
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:24:29.129244+00:00
-- url     : https://prove2.me/theorems/4a506e87-1d32-5747-b167-b39c9f7fb3a3
-- title:
--   Triangle Weight
-- statement:
--   Definitions and structural lemmas for Triangle Weight, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/TriangleWeight.lean

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
@[expose] public noncomputable def triWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (t : Finset V) : ℝ :=
  if t ∈ G.cliqueFinset 3 then
    wΔ - (1 / 2) * ∑ e ∈ triEdges t, ∑ e' : Sym2 V,
      (if K4pair G e e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e then
        F.f (Ghat.edge e) (Ghat.edge e') else 0)
  else 0
end LeanPool.DrossFractionalTriangleDecomposition


