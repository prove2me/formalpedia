-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.deleted_edge_not_in_clique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:32:28.109014+00:00
-- url     : https://prove2.me/submissions/e2ee1ba1-ea26-4e2b-870f-f606031de2d4

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) {e : Sym2 V} (heS : e ∈ S) {n : ℕ} {t : Finset V}
    (ht : t ∈ (G.deleteEdges S).cliqueFinset n) : e ∉ triEdges t := by
  intro het
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hmem := mem_filter.mp het
    have hxt := mem_sym2_iff.mp hmem.1 x (by simp)
    have hyt := mem_sym2_iff.mp hmem.1 y (by simp)
    have hxy : x ≠ y := by simpa using hmem.2
    have hc := (mem_cliqueFinset_iff.mp ht).isClique hxt hyt hxy
    exact (deleteEdges_adj.mp hc).2 heS
end LeanPool.DrossFractionalTriangleDecomposition
