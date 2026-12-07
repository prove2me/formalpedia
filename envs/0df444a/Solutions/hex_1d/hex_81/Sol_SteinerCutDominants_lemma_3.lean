-- Prove2me | solution 1 for SteinerCutDominants.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:05:58.468586+00:00
-- url     : https://prove2.me/submissions/13760f2f-4d96-48af-bd7f-29fcc35e41e7

import Mathlib
import Definitions.hex_12.hex_02.Def_SteinerCutDominants_IsLaminar
import Definitions.hex_b1.hex_14.Def_SteinerCutDominants_intersecting

set_option autoImplicit false

namespace SteinerCutDominants

lemma scd_trich {V : Type} [DecidableEq V] (A L : Finset V) (h : ¬ Intersect A L) :
    (∀ x, x ∈ A → x ∉ L) ∨ A ⊆ L ∨ L ⊆ A := by
  unfold Intersect at h
  by_contra hc
  push_neg at hc
  obtain ⟨⟨x, hxA, hxL⟩, h1, h2⟩ := hc
  rw [Finset.not_subset] at h1 h2
  obtain ⟨y, hyA, hyL⟩ := h1
  obtain ⟨z, hzL, hzA⟩ := h2
  exact h ⟨⟨x, Finset.mem_inter.2 ⟨hxA, hxL⟩⟩, ⟨y, Finset.mem_sdiff.2 ⟨hyA, hyL⟩⟩,
    ⟨z, Finset.mem_sdiff.2 ⟨hzL, hzA⟩⟩⟩

lemma scd_ssub {V : Type} [DecidableEq V] (𝓛 : Finset (Finset V)) (h𝓛 : IsLaminar 𝓛)
    (L S X : Finset V) (hL : L ∈ 𝓛) (hLS : Intersect S L)
    (key : ∀ A : Finset V, ((∀ x, x ∈ A → x ∉ L) ∨ A ⊆ L ∨ L ⊆ A) →
      Intersect X A → Intersect S A)
    (hnot : ¬ Intersect X L) : intersecting X 𝓛 ⊂ intersecting S 𝓛 := by
  have hsub : intersecting X 𝓛 ⊆ intersecting S 𝓛 := by
    intro A hA
    unfold intersecting at hA ⊢
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, key A (scd_trich A L (h𝓛 A hA.1 L hL)) hA.2⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨L, ?_, ?_⟩
  · unfold intersecting
    rw [Finset.mem_filter]
    exact ⟨hL, hLS⟩
  · intro hm
    unfold intersecting at hm
    rw [Finset.mem_filter] at hm
    exact hnot hm.2

end SteinerCutDominants

open SteinerCutDominants in
theorem solution {V : Type} [DecidableEq V] (𝓛 : Finset (Finset V)) (h𝓛 : IsLaminar 𝓛)
    (L S : Finset V) (hL : L ∈ 𝓛) (hLS : Intersect S L) :
    intersecting (S ∩ L) 𝓛 ⊂ intersecting S 𝓛 ∧ intersecting (S ∪ L) 𝓛 ⊂ intersecting S 𝓛 ∧
      intersecting (S \ L) 𝓛 ⊂ intersecting S 𝓛 ∧
        intersecting (L \ S) 𝓛 ⊂ intersecting S 𝓛 := by
  obtain ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩, ⟨s3, hs3⟩⟩ := hLS
  have hLS' : Intersect S L := ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩, ⟨s3, hs3⟩⟩
  simp only [Finset.mem_inter, Finset.mem_sdiff] at hs1 hs2 hs3
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- S ∩ L
    refine scd_ssub 𝓛 h𝓛 L S _ hL hLS' ?_ ?_
    · intro A hA hX
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hX
      simp only [Finset.mem_inter, Finset.mem_sdiff] at ha hb hc
      refine ⟨⟨a, Finset.mem_inter.2 ⟨ha.1.1, ha.2⟩⟩, ⟨b, Finset.mem_sdiff.2 ⟨hb.1.1, hb.2⟩⟩, ?_⟩
      rcases hA with hA | hA | hA
      · exact absurd ha.1.2 (hA a ha.2)
      · exact ⟨c, Finset.mem_sdiff.2 ⟨hc.1, fun h => hc.2 ⟨h, hA hc.1⟩⟩⟩
      · exact absurd (hA hb.1.2) hb.2
    · rintro ⟨-, ⟨x, hx⟩, -⟩
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hx
      exact hx.2 hx.1.2
  · -- S ∪ L
    refine scd_ssub 𝓛 h𝓛 L S _ hL hLS' ?_ ?_
    · intro A hA hX
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hX
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at ha hb hc
      push_neg at hc
      rcases hA with hA | hA | hA
      · refine ⟨?_, ⟨s1, Finset.mem_sdiff.2 ⟨hs1.1, fun h => hA s1 h hs1.2⟩⟩,
          ⟨c, Finset.mem_sdiff.2 ⟨hc.1, hc.2.1⟩⟩⟩
        rcases ha.1 with h | h
        · exact ⟨a, Finset.mem_inter.2 ⟨h, ha.2⟩⟩
        · exact absurd h (hA a ha.2)
      · exact absurd (hA hc.1) hc.2.2
      · refine ⟨⟨s1, Finset.mem_inter.2 ⟨hs1.1, hA hs1.2⟩⟩, ?_,
          ⟨c, Finset.mem_sdiff.2 ⟨hc.1, hc.2.1⟩⟩⟩
        rcases hb.1 with h | h
        · exact ⟨b, Finset.mem_sdiff.2 ⟨h, hb.2⟩⟩
        · exact absurd (hA h) hb.2
    · rintro ⟨-, -, ⟨x, hx⟩⟩
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx
      exact hx.2 (Or.inr hx.1)
  · -- S \ L
    refine scd_ssub 𝓛 h𝓛 L S _ hL hLS' ?_ ?_
    · intro A hA hX
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hX
      simp only [Finset.mem_inter, Finset.mem_sdiff] at ha hb hc
      refine ⟨⟨a, Finset.mem_inter.2 ⟨ha.1.1, ha.2⟩⟩, ⟨b, Finset.mem_sdiff.2 ⟨hb.1.1, hb.2⟩⟩, ?_⟩
      rcases hA with hA | hA | hA
      · exact ⟨c, Finset.mem_sdiff.2 ⟨hc.1, fun h => hc.2 ⟨h, hA c hc.1⟩⟩⟩
      · exact absurd (hA ha.2) ha.1.2
      · exact ⟨s3, Finset.mem_sdiff.2 ⟨hA hs3.1, hs3.2⟩⟩
    · rintro ⟨⟨x, hx⟩, -, -⟩
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hx
      exact hx.1.2 hx.2
  · -- L \ S
    refine scd_ssub 𝓛 h𝓛 L S _ hL hLS' ?_ ?_
    · intro A hA hX
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hX
      simp only [Finset.mem_inter, Finset.mem_sdiff] at ha hb hc
      rcases hA with hA | hA | hA
      · exact absurd ha.1.1 (hA a ha.2)
      · refine ⟨⟨c, Finset.mem_inter.2 ⟨?_, hc.1⟩⟩, ⟨s2, Finset.mem_sdiff.2 ⟨hs2.1, fun h => hs2.2 (hA h)⟩⟩,
          ⟨a, Finset.mem_sdiff.2 ⟨ha.2, ha.1.2⟩⟩⟩
        by_contra h
        exact hc.2 ⟨hA hc.1, h⟩
      · exact absurd (hA hb.1.1) hb.2
    · rintro ⟨-, ⟨x, hx⟩, -⟩
      simp only [Finset.mem_sdiff] at hx
      exact hx.2 hx.1.1

#print axioms solution
