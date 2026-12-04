-- Prove2me | solution 1 for LefebvreLemmas.graph_connected_of_many_edges
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:38.651043+00:00
-- url     : https://prove2.me/submissions/eab04a2f-a08d-4628-9d3a-6862c978228f

import Mathlib

set_option autoImplicit false

private lemma common_nb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    (hdeg : Fintype.card V - 1 ≤ G.degree u + G.degree v) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  by_contra hno
  push Not at hno
  have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hu hv
    exact hno w ((G.mem_neighborFinset u w).1 hu) ((G.mem_neighborFinset v w).1 hv).symm
  have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ (Finset.univ.erase u).erase v := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · have h' := (G.mem_neighborFinset u w).1 h
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨(G.ne_of_adj h').symm, Finset.mem_univ _⟩⟩
      rintro rfl
      exact hadj h'
    · have h' := (G.mem_neighborFinset v w).1 h
      refine Finset.mem_erase.2 ⟨(G.ne_of_adj h').symm, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
      rintro rfl
      exact hadj h'.symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
    G.card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  have h2 : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
  omega

open Finset in
/-- Two distinct vertices have degree sum at least `n - 1`. -/
private lemma degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : (Fintype.card V - 1).choose 2 < G.edgeFinset.card) {u v : V} (huv : u ≠ v) :
    Fintype.card V - 1 ≤ G.degree u + G.degree v := by
  set N := Fintype.card V with hN
  have hn : 2 ≤ N := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
  -- edges of `G` and of `Gᶜ` together: `2|E| + 2|Eᶜ| = n(n-1)`
  have h1 : ∑ x, G.degree x = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ x, Gᶜ.degree x = 2 * #Gᶜ.edgeFinset := Gᶜ.sum_degrees_eq_twice_card_edges
  have hc : ∀ x, Gᶜ.degree x = N - 1 - G.degree x := fun x => G.degree_compl x
  have hlt : ∀ x, G.degree x < N := fun x => G.degree_lt_card_verts x
  have h4 : ∀ x, G.degree x + Gᶜ.degree x = N - 1 := by
    intro x; rw [hc x]; have := hlt x; omega
  have h5 : ∑ x, (G.degree x + Gᶜ.degree x) = N * (N - 1) := by
    simp only [h4, sum_const, card_univ, smul_eq_mul]
    rfl
  rw [sum_add_distrib, h1, h2] at h5
  -- in `Gᶜ`, `u` and `v` are adjacent: their incident edges share only `uv`
  have hinc : Gᶜ.degree u + Gᶜ.degree v ≤ #Gᶜ.edgeFinset + 1 := by
    have hU : Gᶜ.incidenceFinset u ∪ Gᶜ.incidenceFinset v ⊆ Gᶜ.edgeFinset :=
      union_subset (Gᶜ.incidenceFinset_subset u) (Gᶜ.incidenceFinset_subset v)
    have hI : Gᶜ.incidenceFinset u ∩ Gᶜ.incidenceFinset v ⊆ {s(u, v)} := by
      intro e he
      rw [mem_inter] at he
      have := Gᶜ.incidenceSet_inter_incidenceSet_subset huv
        ⟨by simpa [SimpleGraph.mem_incidenceFinset] using he.1,
          by simpa [SimpleGraph.mem_incidenceFinset] using he.2⟩
      simpa using this
    have a1 := card_union_add_card_inter (Gᶜ.incidenceFinset u) (Gᶜ.incidenceFinset v)
    have a2 := card_le_card hU
    have a3 := card_le_card hI
    rw [card_singleton] at a3
    rw [Gᶜ.card_incidenceFinset_eq_degree, Gᶜ.card_incidenceFinset_eq_degree] at a1
    omega
  rw [Nat.choose_two_right, Nat.div_lt_iff_lt_mul (by norm_num)] at hE
  obtain ⟨k, hk⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have p1 : N * (N - 1) = (k + 1) * k + 2 * (k + 1) := by
    rw [hk, show k + 2 - 1 = k + 1 by omega]; ring
  have p2 : (N - 1) * (N - 1 - 1) = (k + 1) * k := by
    rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
  rw [p1] at h5
  rw [p2] at hE
  rw [hc u, hc v] at hinc
  have := hlt u
  have := hlt v
  generalize (k + 1) * k = P at h5 hE
  omega

theorem solution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : (Fintype.card V - 1).choose 2 < G.edgeFinset.card) :
    G.Connected ∧ ∀ u v : V, u ≠ v → G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  have hd : ∀ u v : V, u ≠ v → G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
    intro u v huv
    by_cases h : G.Adj u v
    · exact Or.inl h
    · exact Or.inr (common_nb G huv h (degree_sum G hE huv))
  refine ⟨(SimpleGraph.connected_iff G).2 ⟨fun u v => ?_, inferInstance⟩, hd⟩
  by_cases huv : u = v
  · subst huv
    rfl
  · rcases hd u v huv with h | ⟨w, h1, h2⟩
    · exact h.reachable
    · exact h1.reachable.trans h2.reachable
