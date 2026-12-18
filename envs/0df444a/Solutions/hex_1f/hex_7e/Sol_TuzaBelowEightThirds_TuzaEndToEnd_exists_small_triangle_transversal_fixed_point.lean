-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.exists_small_triangle_transversal_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:49:11.533492+00:00
-- url     : https://prove2.me/submissions/61dc4d33-5f2e-4174-9227-51bcd57e0dab

import Mathlib.Analysis.Real.Sqrt
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_af.hex_cc.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_fixed_point_cluster_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open scoped Classical

theorem solution
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ C : Finset (Sym2 V), C ⊆ G.edgeFinset ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C) ∧
      (C.card : ℝ) + (5 / 132 : ℝ) * (cDelta G : ℝ) ≤
        ((85 + Real.sqrt 382633) / 264 : ℝ) * (nu G : ℝ) := by
  obtain ⟨C, hsub, hcov, hcard⟩ := exists_min_cover_subset G
  refine ⟨C, hsub, ?_, hcard.symm ▸ tuza_fixed_point_cluster_bound G⟩
  intro u v w huv huw hvw
  by_contra! h
  apply (isTriangleCover_iff_cliqueFree_deleteEdges.mp hcov) {u, v, w}
  apply SimpleGraph.is3Clique_triple_iff.mpr
  simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe]
  exact ⟨⟨huv, h.1⟩, ⟨huw, h.2.1⟩, ⟨hvw, h.2.2⟩⟩
