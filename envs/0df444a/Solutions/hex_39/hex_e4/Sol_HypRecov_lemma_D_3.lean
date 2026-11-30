-- Prove2me | solution 1 for HypRecov.lemma_D_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:50.716437+00:00
-- url     : https://prove2.me/submissions/ea0ef74c-2e7e-4873-8589-265fd7b464bd

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_4d.hex_41.Def_HypRecov_twoSection
import Definitions.hex_44.hex_d8.Def_HypRecov_incident

open HypRecov

namespace HypRecov.FC

theorem incident_twoSection_eq {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    incident (twoSection E) S = (bdry E S).biUnion id := by
  ext v
  rw [incident, Finset.mem_filter, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, id, bdry, Finset.mem_filter, twoSection]
  constructor
  · rintro ⟨w, ⟨hne, e, he, hv, hw⟩, hvw⟩
    refine ⟨e, ⟨he, ?_, ?_⟩, hv⟩
    · by_cases hvS : v ∈ S
      · exact ⟨v, Finset.mem_inter.2 ⟨hv, hvS⟩⟩
      · exact ⟨w, Finset.mem_inter.2 ⟨hw, by tauto⟩⟩
    · by_cases hvS : v ∈ S
      · exact ⟨w, Finset.mem_sdiff.2 ⟨hw, hvw.1 hvS⟩⟩
      · exact ⟨v, Finset.mem_sdiff.2 ⟨hv, hvS⟩⟩
  · rintro ⟨e, ⟨he, ⟨a, ha⟩, ⟨b, hb⟩⟩, hv⟩
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    by_cases hvS : v ∈ S
    · refine ⟨b, ⟨?_, e, he, hv, hb.1⟩, ?_⟩
      · rintro rfl; exact hb.2 hvS
      · exact ⟨fun _ => hb.2, fun _ => hvS⟩
    · refine ⟨a, ⟨?_, e, he, hv, ha.1⟩, ?_⟩
      · rintro rfl; exact hvS ha.2
      · exact ⟨fun h => absurd h hvS, fun h => absurd ha.2 h⟩

end HypRecov.FC

open HypRecov.FC in
theorem solution {n : ℕ} (E : Finset (Finset (Fin n))) (r : ℕ) (hr : 2 ≤ r)
    (hE : ∀ e ∈ E, e.card = r) (S : Finset (Fin n)) :
    incident (twoSection E) S = (bdry E S).biUnion id ∧
    (0 < (incident (twoSection E) S).card → r ≤ (incident (twoSection E) S).card) ∧
    ((incident (twoSection E) S).card = r ↔ cut E S = 1) := by
  have hU := incident_twoSection_eq E S
  have hbE : ∀ e ∈ bdry E S, e ∈ E := fun e he => (Finset.mem_filter.1 he).1
  have hsub : ∀ e ∈ bdry E S, e ⊆ (bdry E S).biUnion id := fun e he =>
    Finset.subset_biUnion_of_mem id he
  refine ⟨hU, ?_, ?_⟩
  · intro hpos
    rw [hU] at hpos ⊢
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
    obtain ⟨e, he, -⟩ := Finset.mem_biUnion.1 hv
    rw [← hE e (hbE e he)]
    exact Finset.card_le_card (hsub e he)
  · rw [hU]
    constructor
    · intro hcard
      -- every boundary edge equals the union
      have heq : ∀ e ∈ bdry E S, e = (bdry E S).biUnion id := fun e he =>
        Finset.eq_of_subset_of_card_le (hsub e he) (by rw [hcard, hE e (hbE e he)])
      have hne : (bdry E S).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h] at hcard
        simp at hcard
        omega
      unfold cut
      rw [Finset.card_eq_one]
      obtain ⟨e, he⟩ := hne
      refine ⟨e, Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun f hf => ?_⟩⟩
      rw [heq f hf, ← heq e he]
    · intro h1
      unfold cut at h1
      obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
      rw [he]
      simp only [Finset.singleton_biUnion, id]
      exact hE e (hbE e (by rw [he]; exact Finset.mem_singleton_self e))
