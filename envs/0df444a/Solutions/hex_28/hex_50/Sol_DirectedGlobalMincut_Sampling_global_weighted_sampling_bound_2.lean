-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.global_weighted_sampling_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:00.961138+00:00
-- url     : https://prove2.me/submissions/71a7e490-c946-43e3-adda-9913bf20bdac

import Mathlib
import Theorems.hex_7a.hex_dd.Thm_DirectedGlobalMincut_Sampling_weighted_sampling_one_respect_bound

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

lemma GWS.rev_entering {n m : ℕ} (G : Graph n m) (S : Finset (Fin n)) :
    (reverseGraph G).enteringArcs (Finset.univ \ S) = G.enteringArcs S := by
  ext e
  simp only [Digraph.enteringArcs, reverseGraph, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  tauto

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsCut S → L ≤ ∑ e ∈ G.enteringArcs S, w e) (t : ℕ) :
    ∃ μ₁ μ₂ : PMF (Finset (Fin m)), (∀ T ∈ μ₁.support, IsTree G r T) ∧
      (∀ T ∈ μ₂.support, IsTree (reverseGraph G) r T) ∧
      ∀ S, IsCut S →
        (r ∉ S → 2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
          ∑ T, (μ₁ T).toReal * (if OneRespects G T S then 1 else 0)) ∧
        (r ∈ S → 2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
          ∑ T, (μ₂ T).toReal *
            (if OneRespects (reverseGraph G) T (Finset.univ \ S) then 1 else 0)) := by
  have h1 : ∀ S, IsRootedCut r S → L ≤ ∑ e ∈ G.enteringArcs S, w e := by
    intro S ⟨hne, hr⟩
    exact hcut S ⟨hne, fun h => hr (h ▸ Finset.mem_univ r)⟩
  have h2 : ∀ U, IsRootedCut r U → L ≤ ∑ e ∈ (reverseGraph G).enteringArcs U, w e := by
    intro U ⟨hne, hr⟩
    have hU : Finset.univ \ (Finset.univ \ U) = U := by ext; simp
    rw [← hU, GWS.rev_entering]
    refine hcut _ ⟨⟨r, by simp [hr]⟩, fun h => ?_⟩
    obtain ⟨u, hu⟩ := hne
    have : u ∈ Finset.univ \ U := by rw [h]; exact Finset.mem_univ u
    simp [hu] at this
  obtain ⟨μ₁, hμ₁, hb₁⟩ := weighted_sampling_one_respect_bound G r w hw L hL h1 t
  obtain ⟨μ₂, hμ₂, hb₂⟩ := weighted_sampling_one_respect_bound (reverseGraph G) r w hw L hL h2 t
  refine ⟨μ₁, μ₂, hμ₁, hμ₂, fun S hS => ⟨fun hr => hb₁ S ⟨hS.1, hr⟩, fun hr => ?_⟩⟩
  have hU : IsRootedCut r (Finset.univ \ S) := by
    refine ⟨?_, by simp [hr]⟩
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hS.2 (Finset.eq_univ_of_forall fun v => h (Finset.mem_univ v))
  have := hb₂ _ hU
  rw [GWS.rev_entering] at this
  exact this
