-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.handshake
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:40.698159+00:00
-- url     : https://prove2.me/submissions/979c90b8-0bb7-448c-b277-d23f431c5523

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Theorems.hex_86.hex_ad.Thm_LeanPool_DrossFractionalTriangleDecomposition_triEdges_card_of_isNClique
public import Theorems.hex_07.hex_18.Thm_LeanPool_DrossFractionalTriangleDecomposition_triEdges_subset_edgeFinset


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, triThrough G e = 3 * (G.cliqueFinset 3).card := by
  simp_rw [triThrough, Finset.card_filter]
  rw [Finset.sum_comm,
    show 3 * (G.cliqueFinset 3).card = ∑ _t ∈ G.cliqueFinset 3, 3 by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (triEdges_subset_edgeFinset G ht)]
  exact triEdges_card_of_isNClique G ((SimpleGraph.mem_cliqueFinset_iff).mp ht)
end LeanPool.DrossFractionalTriangleDecomposition
