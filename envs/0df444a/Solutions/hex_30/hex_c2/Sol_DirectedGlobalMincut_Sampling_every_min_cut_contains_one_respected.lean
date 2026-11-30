-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.every_min_cut_contains_one_respected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:20:35.833139+00:00
-- url     : https://prove2.me/submissions/af8dc602-886c-4bad-8368-440f34774492

import Mathlib
import Theorems.hex_84.hex_c7.Thm_DirectedGlobalMincut_Sampling_simultaneous_one_respecting_arborescence

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, w e = lam) :
    ∃ T, IsTree G r T ∧ ∀ S, IsRootedMinimum G w r S →
      ∃ S' ⊆ S, IsRootedMinimum G w r S' ∧ OneRespects G T S' := by
  obtain ⟨T, hT, hall⟩ := simultaneous_one_respecting_arborescence G r w hw lam hlam hcut hmin
  refine ⟨T, hT, fun S hS => ?_⟩
  let F := Finset.univ.filter (fun S' : Finset (Fin n) => IsRootedMinimum G w r S' ∧ S' ⊆ S)
  have hF : F.Nonempty := ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS, le_refl _⟩⟩
  obtain ⟨S₀, hS₀F, hS₀min⟩ := F.exists_min_image Finset.card hF
  obtain ⟨-, hS₀, hS₀S⟩ := Finset.mem_filter.1 hS₀F
  refine ⟨S₀, hS₀S, hS₀, hall S₀ hS₀ fun S' hS' hsub => ?_⟩
  have hle := hS₀min S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS', hsub.trans hS₀S⟩)
  exact Finset.eq_of_subset_of_card_le hsub hle
