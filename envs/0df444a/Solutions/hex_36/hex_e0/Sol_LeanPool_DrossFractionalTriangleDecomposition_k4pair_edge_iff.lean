-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.k4pair_edge_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:26:46.380853+00:00
-- url     : https://prove2.me/submissions/b08900f9-b678-41e0-978e-634b6d09ca23

module
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Definitions.hex_ee.hex_eb.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
public import Definitions.hex_76.hex_98.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutBridges
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_c8.hex_12.Thm_LeanPool_DrossFractionalTriangleDecomposition_card4_pairwise
public import Theorems.hex_8c.hex_09.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_iff_clique
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    {c d : V} (hcd : G.Adj c d) :
    K4pair G (s(u, v)) (s(c, d)) ↔
      (c ∈ G.neighborFinset u ∩ G.neighborFinset v ∧
        d ∈ G.neighborFinset u ∩ G.neighborFinset v) := by
  rw [k4pair_iff_clique, SimpleGraph.isNClique_iff]
  simp only [Finset.mem_inter, mem_neighborFinset]
  constructor
  · rintro ⟨hcl, hcard⟩
    obtain ⟨_, hac, had, hbc, hbd, _⟩ := card4_pairwise hcard
    exact ⟨⟨hcl (by simp) (by simp) hac, hcl (by simp) (by simp) hbc⟩,
      hcl (by simp) (by simp) had, hcl (by simp) (by simp) hbd⟩
  · rintro ⟨⟨huc, hvc⟩, hud, hvd⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hxy
          | assumption
          | (exact huv) | exact huv.symm
          | exact huc | exact huc.symm | exact hud | exact hud.symm
          | exact hvc | exact hvc.symm | exact hvd | exact hvd.symm
          | exact hcd | exact hcd.symm
    · have : u ≠ v := huv.ne
      have : u ≠ c := huc.ne
      have : u ≠ d := hud.ne
      have : v ≠ c := hvc.ne
      have : v ≠ d := hvd.ne
      have : c ≠ d := hcd.ne
      rw [show ({u, v, c, d} : Finset V).card = 4 from by
        rw [Finset.card_insert_of_notMem (by simp_all), Finset.card_insert_of_notMem (by simp_all),
          Finset.card_insert_of_notMem (by simp_all), Finset.card_singleton]]
end LeanPool.DrossFractionalTriangleDecomposition
