-- Prove2me | solution 1 for CoherentZThreshold.eq_112
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:18:33.409142+00:00
-- url     : https://prove2.me/submissions/62e8ea55-182d-4f50-b294-da16b2471a06

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology
open CoherentZThreshold

/-- **Eq. (112)** (p. 12). For an `(r, c)`-QLDPC code, every vertex of the adjacency graph `G_X` has
degree at most `c(r − 1)`, so the maximum degree satisfies `∆ ≤ c(r − 1)`. -/
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (r c : ℕ) (hC : C.IsQLDPC r c) :
    ∀ j : Fin n, degree C.HX j ≤ c * (r - 1) := by
  classical
  intro j
  obtain ⟨hr, -, hc, -⟩ := hC
  unfold degree
  have hsub : (Finset.univ.filter fun j' => (adjGraph C.HX).Adj j j') ⊆
      (Finset.univ.filter fun i => C.HX i j ≠ 0).biUnion
        (fun i => (Finset.univ.filter fun j' => C.HX i j' ≠ 0).erase j) := by
    intro j' hj'
    rw [Finset.mem_filter] at hj'
    obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hj'.2
    rw [Finset.mem_biUnion]
    rcases h with ⟨i, hi, hi'⟩ | ⟨i, hi', hi⟩
    · exact ⟨i, by simp [hi], by simp [hi', Ne.symm hne]⟩
    · exact ⟨i, by simp [hi], by simp [hi', Ne.symm hne]⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hterm : ∀ i ∈ (Finset.univ.filter fun i => C.HX i j ≠ 0),
      ((Finset.univ.filter fun j' => C.HX i j' ≠ 0).erase j).card ≤ r - 1 := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.card_erase_of_mem (by simp [hi.2])]
    exact Nat.sub_le_sub_right (hr i) 1
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hc j)


