-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.cliqueFinset_deleteEdges_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:32:27.198157+00:00
-- url     : https://prove2.me/submissions/970771ff-fb42-4862-883f-e53d751b8ad2

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (n : ℕ) :
    (G.deleteEdges S).cliqueFinset n ⊆ G.cliqueFinset n := by
  intro t ht
  rw [mem_cliqueFinset_iff] at ht ⊢
  exact ht.mono (deleteEdges_le _)
end LeanPool.DrossFractionalTriangleDecomposition
