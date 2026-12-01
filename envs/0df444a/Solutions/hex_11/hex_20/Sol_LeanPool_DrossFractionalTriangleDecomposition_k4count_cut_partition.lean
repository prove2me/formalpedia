-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.k4count_cut_partition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:27:47.358296+00:00
-- url     : https://prove2.me/submissions/236ea577-540c-4c37-9bcd-a92e31568d68

module
public import Definitions.hex_d6.hex_fa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutCapacity
public import Mathlib.Tactic.Linarith
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Theorems.hex_d2.hex_c7.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_count_eq


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (wΔ : ℝ)
    (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    numK4Through G u v =
      ((cutA G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card +
      ((cutB G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card := by
  have hpart : G.edgeFinset.filter (fun e' => K4pair G (s(u, v)) e') =
      (cutA G wΔ C).filter (fun e' => K4pair G (s(u, v)) e') ∪
      (cutB G wΔ C).filter (fun e' => K4pair G (s(u, v)) e') := by
    unfold cutA cutB
    rw [Finset.filter_filter, Finset.filter_filter, ← Finset.filter_or]
    apply Finset.filter_congr
    intro e' _
    tauto
  have hdisj : Disjoint
      ((cutA G wΔ C).filter (fun e' => K4pair G (s(u, v)) e'))
      ((cutB G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')) := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_filter, cutA, Finset.mem_filter] at he
    rw [Finset.mem_filter, cutB, Finset.mem_filter] at he'
    exact he'.1.2 he.1.2
  rw [← k4pair_count_eq G huv, hpart, Finset.card_union_of_disjoint hdisj]
end LeanPool.DrossFractionalTriangleDecomposition
