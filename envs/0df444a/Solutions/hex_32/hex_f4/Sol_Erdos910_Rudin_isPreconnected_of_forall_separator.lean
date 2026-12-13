-- Prove2me | solution 1 for Erdos910.Rudin.isPreconnected_of_forall_separator
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:22.148995+00:00
-- url     : https://prove2.me/submissions/42131e3a-7345-4aed-909e-c80fc4ea7b7d

import Mathlib
import Definitions.hex_8a.hex_a2.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]
theorem solution [T5Space E] {K N : Set E} (hK : IsClosed K)
    (hNK : N ⊆ K) (h : ∀ F, IsSeparator K F → (N ∩ F).Nonempty) : IsPreconnected N := by
  intro u v hu hv hsub hNu hNv
  by_contra huv
  rw [not_nonempty_iff_eq_empty] at huv
  set A := N ∩ u
  set B := N ∩ v
  have hAv : Disjoint A v := by
    rw [disjoint_iff_inter_eq_empty, ← huv]; ext x; simp [A, and_assoc]
  have hBu : Disjoint B u := by
    rw [disjoint_iff_inter_eq_empty, ← huv]; ext x
    simp only [B, mem_inter_iff]; tauto
  -- `A` and `B` are separated sets.
  have h1 : Disjoint (closure A) B :=
    (hAv.closure_left hv).mono_right inter_subset_right
  have h2 : Disjoint A (closure B) :=
    ((hBu.closure_left hu).mono_right inter_subset_right).symm
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    (separatedNhds_iff_disjoint.2 (completely_normal h1 h2))
  have hsep : IsSeparator K (K \ (U ∪ V)) := by
    refine ⟨hK.sdiff (hU.union hV), sdiff_subset, U, V, hU, hV, hUV, ?_, ?_, ?_⟩
    · intro x hx; by_contra hx'; exact hx.2 ⟨hx.1, hx'⟩
    · obtain ⟨x, hx⟩ := hNu
      exact ⟨x, ⟨hNK hx.1, fun h => h.2 (Or.inl (hAU hx))⟩, hAU hx⟩
    · obtain ⟨x, hx⟩ := hNv
      exact ⟨x, ⟨hNK hx.1, fun h => h.2 (Or.inr (hBV hx))⟩, hBV hx⟩
  obtain ⟨x, hxN, -, hxUV⟩ := h _ hsep
  rcases hsub hxN with hxu | hxv
  · exact hxUV (Or.inl (hAU ⟨hxN, hxu⟩))
  · exact hxUV (Or.inr (hBV ⟨hxN, hxv⟩))
