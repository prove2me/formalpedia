-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.swap_structure_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:12:44.036819+00:00
-- url     : https://prove2.me/submissions/9359f870-f18c-4a44-bf68-44bb0c22cbfd

import Mathlib
import Theorems.hex_6a.hex_a0.Thm_DirectedGlobalMincut_Sampling_swap_structure_flow
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1
import Theorems.hex_fd.hex_3d.Thm_DirectedGlobalMincut_Sampling_two_arborescence_decomposition

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace SSD

variable {n m : ℕ}

lemma card_R {G : Graph n m} {r : Fin n} {R : Finset (Fin m)} (hnr : ∀ a ∈ R, G.head a ≠ r)
    (hun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) : R.card = n - 1 := by
  have hc : R.card = (Finset.univ.erase r).card := by
    apply Finset.card_bij (fun a _ => G.head a)
    · intro a ha; simp [hnr a ha]
    · intro a ha b hb hab
      obtain ⟨c, _, hc⟩ := hun (G.head a) (hnr a ha)
      exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm
    · intro v hv
      obtain ⟨a, ⟨ha, hav⟩, _⟩ := hun v (Finset.ne_of_mem_erase hv)
      exact ⟨a, ha, hav⟩
  rw [hc, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem main (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hsub : R ⊆ G.arcs) (hnr : ∀ a ∈ R, G.head a ≠ r)
    (hun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (hsurj : ∀ e ∈ R, ∃ f, σ f = e) :
    (∀ S, IsRootedCut r S → 2 ≤ (T ∩ G.enteringArcs S).card + (R ∩ G.enteringArcs S).card) ∧
    ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0) := by
  obtain ⟨g, hg, hproj⟩ := swap_structure_flow G r T R 0 hsub hnr hun σ hσ hmem hsurj
  have hcut : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0)) := by
    intro S hS
    have h := claim_4_1 G r T hT 0 g hg S hS
    rw [hproj] at h
    unfold cutWeight incidence at h
    have : (2 : ℝ) ≤ ((∑ e ∈ G.enteringArcs S,
        ((if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0)) : ℕ) : ℝ) := by
      push_cast
      convert h using 2 with e
    exact_mod_cast this
  refine ⟨fun S hS => ?_, ?_⟩
  · have h := hcut S hS
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at h
    simp only [Nat.cast_id] at h
    have e1 : (Finset.filter (fun e => e ∈ T) (G.enteringArcs S)) = T ∩ G.enteringArcs S := by
      ext e; simp [and_comm]
    have e2 : (Finset.filter (fun e => e ∈ R) (G.enteringArcs S)) = R ∩ G.enteringArcs S := by
      ext e; simp [and_comm]
    rw [e1, e2] at h
    exact h
  · apply two_arborescence_decomposition G r T hT (fun e => if e ∈ R then 1 else 0)
    · rw [Finset.sum_boole]
      simp only [Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact card_R hnr hun
    · exact hcut

end SSD

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hsub : R ⊆ G.arcs) (hnr : ∀ a ∈ R, G.head a ≠ r)
    (hun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (hsurj : ∀ e ∈ R, ∃ f, σ f = e) :
    (∀ S, IsRootedCut r S → 2 ≤ (T ∩ G.enteringArcs S).card + (R ∩ G.enteringArcs S).card) ∧
    ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0) :=
  SSD.main G r T R hT hsub hnr hun σ hσ hmem hsurj
