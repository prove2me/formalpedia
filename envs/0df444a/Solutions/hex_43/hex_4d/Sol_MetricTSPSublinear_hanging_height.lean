-- Prove2me | solution 1 for MetricTSPSublinear.hanging_height
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:13.895639+00:00
-- url     : https://prove2.me/submissions/751800c1-f1ea-40ca-bde0-736b8cff5c38

import Mathlib
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_f3.hex_27.Def_MetricTSPSublinear_hull
import Definitions.hex_40.hex_93.Def_MTSPR_MATH1

open MetricTSPSublinear

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (E : Finset (Sym2 (Fin n))) (w' : Sym2 (Fin n) → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w' e) (hdom : ∀ u v, treeDist E w' u v ≤ d u v)
    (S N : Finset (Fin n)) (r : ℝ) (hN : ∀ v, ∃ u ∈ N, d v u ≤ r) (v x : Fin n) (hx : x ∈ S ∪ N) :
    ∑ e ∈ pathEdges E v x \ hull E (S ∪ N), w' e ≤ r := by
  obtain ⟨u, hu, hdu⟩ := hN v
  have hsub : pathEdges E v x \ hull E (S ∪ N) ⊆ pathEdges E v u := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have := MTSP813.pathEdges_triangle E v u x he.1
    rcases Finset.mem_union.mp this with h | h
    · exact h
    · exfalso; apply he.2
      unfold hull
      rw [Finset.mem_filter]
      exact ⟨MTSP813.pathEdges_subset E u x h, u, Finset.mem_union_right _ hu, x, hx, h⟩
  calc ∑ e ∈ pathEdges E v x \ hull E (S ∪ N), w' e ≤ ∑ e ∈ pathEdges E v u, w' e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun e he _ => hw e (MTSP813.pathEdges_subset E v u he))
    _ = treeDist E w' v u := rfl
    _ ≤ d v u := hdom v u
    _ ≤ r := hdu
