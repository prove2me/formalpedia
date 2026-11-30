-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.swap_pair_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:49:38.363908+00:00
-- url     : https://prove2.me/submissions/fa21649c-ce79-44df-adaf-759e5ba4063a

import Mathlib
import Theorems.hex_9e.hex_ef.Thm_DirectedGlobalMincut_Sampling_assignment_flow
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1
import Theorems.hex_fd.hex_3d.Thm_DirectedGlobalMincut_Sampling_two_arborescence_decomposition

open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hsub : R ⊆ G.arcs) (hroot : ∀ a ∈ R, G.head a ≠ r)
    (huniq : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ) (hsurj : ∀ e ∈ R, ∃ f, σ f = e)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) :
    ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0) := by
  classical
  obtain ⟨g, hg, hp, -⟩ := assignment_flow G r T R hsub hroot huniq σ hσ hsurj hmem (fun _ => 0)
  have hc41 := claim_4_1 G r T hT (fun _ => 0) g hg
  have hR : R.card = n - 1 := by
    have : R.card = (Finset.univ.erase r).card := by
      apply Finset.card_bij (fun a _ => G.head a)
      · intro a ha; rw [Finset.mem_erase]; exact ⟨hroot a ha, Finset.mem_univ _⟩
      · intro a ha b hb hab
        obtain ⟨c, _, hcu⟩ := huniq (G.head a) (hroot a ha)
        exact (hcu a ⟨ha, rfl⟩).trans (hcu b ⟨hb, hab.symm⟩).symm
      · intro v hv
        obtain ⟨a, ⟨haR, hav⟩, _⟩ := huniq v (Finset.ne_of_mem_erase hv)
        exact ⟨a, haR, hav⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  apply two_arborescence_decomposition G r T hT (fun e => if e ∈ R then 1 else 0)
  · rw [Finset.sum_boole]; simp [hR]
  · intro S hS
    have h := hc41 S hS
    rw [hp] at h
    unfold cutWeight incidence at h
    have : ((∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0)) : ℕ) : ℝ) =
        ∑ e ∈ G.enteringArcs S, ((if e ∈ T then (1 : ℝ) else 0) + (if e ∈ R then 1 else 0)) := by
      push_cast
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> norm_num
    have h2 : (2 : ℝ) ≤ ((∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0)) : ℕ) : ℝ) := by
      rw [this]; convert h using 3
    exact_mod_cast h2
