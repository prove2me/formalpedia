-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triEdges_heavy_triangle_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:32:31.005265+00:00
-- url     : https://prove2.me/submissions/fdd4a475-8399-4e74-b35e-0235c50f40f1

module
public import Definitions.hex_fe.hex_a5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_NoHeavyTriangle
public import Aesop
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry
public import Theorems.hex_cc.hex_e6.Thm_LeanPool_DrossFractionalTriangleDecomposition_heavy_triangle_vertices_distinct
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*}
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableEq V] {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    #(triEdges {u, v, w}) = 3 := by
  have hne := heavy_triangle_vertices_distinct G huv huw hvw
  have heq : triEdges {u, v, w} = {s(u, v), s(u, w), s(v, w)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [triEdges, mem_filter, mem_sym2_iff, mem_insert, mem_singleton,
        Sym2.mk_isDiag_iff, Sym2.eq_iff]
      aesop
  rw [heq]
  simp [hne.1, hne.2.1, hne.2.2]
end LeanPool.DrossFractionalTriangleDecomposition
