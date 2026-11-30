-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.tree_arcs_count_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:36:48.782832+00:00
-- url     : https://prove2.me/submissions/dd443b73-2a2e-4a5a-b06e-a33fa9d9d64a

import Mathlib
import Theorems.hex_0b.hex_fd.Thm_DirectedGlobalMincut_Sampling_cut_polytope_indegree
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card
import Theorems.hex_5b.hex_ca.Thm_DirectedGlobalMincut_Sampling_arborescence_crosses

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hr : r ∉ S) :
    (T ∩ G.enteringArcs S).card +
      (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card = S.card := by
  have htot : ∑ e, incidence T e = (n : ℝ) - 1 := by
    simp only [incidence]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      (tree_card G r T hT).1, Nat.cast_sub (Fin.pos r), Nat.cast_one]
  have hcut : ∀ U, IsRootedCut r U →
      2 ≤ cutWeight G (fun e => incidence T e + incidence T e) U := by
    intro U hU
    have h1 := arborescence_crosses G r T hT U hU
    unfold cutWeight
    have : ∑ e ∈ G.enteringArcs U, (incidence T e + incidence T e) =
        2 * ((T ∩ G.enteringArcs U).card : ℝ) := by
      simp only [incidence]
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_comm]
      ring
    rw [this]
    have : (1 : ℝ) ≤ ((T ∩ G.enteringArcs U).card : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨hdeg, -, harc, -⟩ := cut_polytope_indegree G r T hT (incidence T)
    (fun e => by unfold incidence; split_ifs <;> norm_num) htot hcut
  have hsub : T ⊆ G.arcs := by
    intro e he
    by_contra h
    have := harc e h
    simp [incidence, he] at this
  have hdeg' : ∀ v, v ≠ r → (T.filter (fun e => G.head e = v)).card = 1 := by
    intro v hv
    have h := hdeg v hv
    simp only [incidence] at h
    rw [Finset.sum_boole] at h
    have e : (G.arcs.filter (fun e => G.head e = v)).filter (fun e => e ∈ T) =
        T.filter (fun e => G.head e = v) := by
      ext e; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨hsub h2, h1⟩, h2⟩
    rw [e] at h
    exact_mod_cast h
  set s := T.filter (fun e => G.head e ∈ S) with hs
  have hscard : s.card = S.card := by
    have hmaps : (s : Set (Fin m)).MapsTo G.head S := by
      intro x hx
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.card_eq_sum_ones S]
    apply Finset.sum_congr rfl
    intro b hb
    have hbr : b ≠ r := fun h => hr (h ▸ hb)
    have : s.filter (fun e => G.head e = b) = T.filter (fun e => G.head e = b) := by
      ext e; simp only [hs, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hb⟩, h2⟩
    rw [this, hdeg' b hbr]
  have hsplit := Finset.card_filter_add_card_filter_not (s := s)
    (fun e => G.tail e ∈ S)
  have e1 : s.filter (fun e => G.tail e ∈ S) =
      T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S) := by
    ext e; simp only [hs, Finset.mem_filter]; tauto
  have e2 : s.filter (fun e => ¬ G.tail e ∈ S) = T ∩ G.enteringArcs S := by
    ext e
    simp only [hs, Finset.mem_filter, Finset.mem_inter, Digraph.enteringArcs]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, hsub h1, h3, h2⟩
    · rintro ⟨h1, -, h3, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [e1, e2] at hsplit
  omega
