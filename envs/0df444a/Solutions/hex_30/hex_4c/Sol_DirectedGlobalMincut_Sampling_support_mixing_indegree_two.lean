-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.support_mixing_indegree_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:25:08.118596+00:00
-- url     : https://prove2.me/submissions/23b744d8-72ac-401e-8bc1-b78ba002ba77

import Mathlib
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (f : Fin m → ℕ) (hf : ∑ e, f e = n - 1)
    (hc : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f e)) :
    (∀ v, v ≠ r → ∑ e ∈ G.enteringArcs {v}, ((if e ∈ T then 1 else 0) + f e) = 2) ∧
      ∀ e, (e ∈ T ∨ f e ≠ 0) → e ∈ G.arcs ∧ G.tail e ≠ G.head e ∧ G.head e ≠ r := by
  set g : Fin m → ℕ := fun e => (if e ∈ T then 1 else 0) + f e with hg
  have hTc := (tree_card G r T hT).1
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      obtain ⟨A, -, -, -⟩ := hT
      exact Fin.elim0 A.root
    · exact h
  have htot : ∑ e, g e = 2 * (n - 1) := by
    simp only [hg, Finset.sum_add_distrib, hf, Finset.sum_boole]
    have : (Finset.univ.filter (fun e => e ∈ T)) = T := by ext; simp
    rw [this, hTc]; push_cast; ring
  let P : Fin m → Prop := fun e => e ∈ G.arcs ∧ G.tail e ≠ G.head e ∧ G.head e ≠ r
  have hent : ∀ v, v ≠ r → G.enteringArcs {v} =
      (Finset.univ.filter P).filter (fun e => G.head e = v) := by
    intro v hv
    ext e
    simp only [Digraph.enteringArcs, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
      true_and, P]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, by rw [h3]; exact h2, by rw [h3]; exact hv⟩, h3⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, by rw [← h4]; exact h2, h4⟩
  have hD : ∑ v ∈ Finset.univ.erase r, ∑ e ∈ G.enteringArcs {v}, g e =
      ∑ e ∈ Finset.univ.filter P, g e := by
    rw [Finset.sum_congr rfl (fun v hv => by rw [hent v (Finset.ne_of_mem_erase hv)])]
    apply Finset.sum_fiberwise_of_maps_to
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at he
    exact Finset.mem_erase.2 ⟨he.2.2, Finset.mem_univ _⟩
  have hlow : ∀ v ∈ Finset.univ.erase r, 2 ≤ ∑ e ∈ G.enteringArcs {v}, g e := by
    intro v hv
    exact hc {v} ⟨by simp, by simpa [eq_comm] using Finset.ne_of_mem_erase hv⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ P g
  have hcard : (Finset.univ.erase r).card = n - 1 := by simp
  have hge : 2 * (n - 1) ≤ ∑ v ∈ Finset.univ.erase r, ∑ e ∈ G.enteringArcs {v}, g e := by
    have := Finset.card_nsmul_le_sum _ _ 2 hlow
    rw [hcard, smul_eq_mul] at this; linarith
  rw [htot, ← hD] at hsplit
  have hrest : ∑ e ∈ Finset.univ.filter (fun e => ¬ P e), g e = 0 := by omega
  have hP : ∑ v ∈ Finset.univ.erase r, ∑ e ∈ G.enteringArcs {v}, g e = 2 * (n - 1) := by omega
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · have hle : ∀ u ∈ Finset.univ.erase r, (2 : ℕ) ≤ ∑ e ∈ G.enteringArcs {u}, g e := hlow
    have hsum : ∑ u ∈ Finset.univ.erase r, (2 : ℕ) =
        ∑ u ∈ Finset.univ.erase r, ∑ e ∈ G.enteringArcs {u}, g e := by
      rw [hP, Finset.sum_const, hcard, smul_eq_mul, mul_comm]
    have := (Finset.sum_eq_sum_iff_of_le hle).1 hsum v (Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩)
    exact this.symm
  · by_contra hne
    have h0 := (Finset.sum_eq_zero_iff.1 hrest) e (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    simp only [hg] at h0
    rcases he with he | he
    · simp [he] at h0
    · omega
