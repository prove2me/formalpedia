-- Prove2me | Definitions.hex_ee.hex_eb.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:22:56.147485+00:00
-- url     : https://prove2.me/theorems/eeeb533c-3987-5191-b60a-075a17ec2cea
-- title:
--   K4 Counting
-- statement:
--   Definitions and structural lemmas for K4 Counting, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/K4Counting.lean

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
@[expose] public def codeg (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (G.neighborFinset u ∩ G.neighborFinset v).card
open scoped Classical in
/-- The number of `K₄`'s containing edge `uv`: edges of `G` both of whose endpoints are
common neighbours of `u` and `v` (each such edge `{w,x}` completes `{u,v,w,x}` to a `K₄`). -/
@[expose] public noncomputable def numK4Through (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : ℕ :=
  (G.edgeFinset.filter
    (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∩ G.neighborFinset v)).card
def orderedPairsIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (V × V) := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
end LeanPool.DrossFractionalTriangleDecomposition


