-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_cut_positive_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:23.780869+00:00
-- url     : https://prove2.me/submissions/c395d934-3a73-458e-b816-12e04ee4f187

import Mathlib
import Theorems.hex_b0.hex_c1.Thm_DirectedGlobalMincut_Sampling_tree_exists_iff_cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) :
    ((∃ T, IsTree G r T) ∧ ∃ T, IsTree (reverseGraph G) r T) ↔
      ∀ S : Finset (Fin n), IsCut S → 1 ≤ (G.enteringArcs S).card := by
  have hrev : ∀ S : Finset (Fin n), (reverseGraph G).enteringArcs (Finset.univ \ S) =
      G.enteringArcs S := by
    intro S; ext a
    simp [Digraph.enteringArcs, reverseGraph, and_comm]
  rw [tree_exists_iff_cuts, tree_exists_iff_cuts]
  constructor
  · rintro ⟨h1, h2⟩ S ⟨hne, hnu⟩
    by_cases hr : r ∈ S
    · have hc : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h
        apply hnu; rw [Finset.sdiff_eq_empty_iff_subset] at h
        exact Finset.eq_univ_of_forall (fun x => h (Finset.mem_univ x))
      have := h2 (Finset.univ \ S) ⟨hc, by simp [hr]⟩
      rwa [hrev] at this
    · exact h1 S ⟨hne, hr⟩
  · intro h
    refine ⟨fun S hS => h S ⟨hS.1, fun hu => hS.2 (hu ▸ Finset.mem_univ r)⟩, fun S hS => ?_⟩
    have hS' : Finset.univ \ (Finset.univ \ S) = S := by simp
    have := h (Finset.univ \ S) ⟨⟨r, by simp [hS.2]⟩, fun hu => ?_⟩
    · rw [← hrev, hS'] at this; exact this
    · obtain ⟨v, hv⟩ := hS.1
      have : v ∈ Finset.univ \ S := by rw [hu]; exact Finset.mem_univ v
      simp [hv] at this
