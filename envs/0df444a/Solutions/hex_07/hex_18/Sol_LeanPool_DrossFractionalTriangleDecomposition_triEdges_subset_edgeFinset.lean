-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triEdges_subset_edgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:06.654197+00:00
-- url     : https://prove2.me/submissions/c0a09b7a-6c72-410f-b286-5763df166b2d

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : Finset V} (ht : t ∈ G.cliqueFinset 3) : triEdges t ⊆ G.edgeFinset := by
  rw [mem_cliqueFinset_iff] at ht
  intro e he
  unfold triEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨hmem, hdiag⟩ := he
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mk_mem_sym2_iff] at hmem
    rw [Sym2.mk_isDiag_iff] at hdiag
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ht.1 hmem.1 hmem.2 hdiag
end LeanPool.DrossFractionalTriangleDecomposition
