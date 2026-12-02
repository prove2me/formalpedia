-- Prove2me | solution 1 for ARGFContract.Hardness.Supplement.lemma_B_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:30:39.916705+00:00
-- url     : https://prove2.me/submissions/798cfe2a-d1ad-482d-b15d-aa95b9d86e04

import Mathlib
import Definitions.hex_aa.hex_1d.Def_ARGFContract_Hardness_Supplement_Prefixes

section
open Finset

namespace ARGFContract.Dev.B5
open ARGFContract.Hardness.Supplement

theorem swap_prof {n K : ℕ} (cl : Fin n → Fin K) (S : Finset (Fin n)) (i j : Fin n)
    (hi : i ∈ S) (hj : j ∉ S) (hc : cl i = cl j) (b : Fin K) :
    (insert j (S.erase i) ∩ block cl b).card = (S ∩ block cl b).card := by
  by_cases hb : cl i = b
  · have hiB : i ∈ S ∩ block cl b := by simp [block, hi, hb]
    have hjB : j ∉ (S ∩ block cl b).erase i := by simp [hj]
    have : insert j (S.erase i) ∩ block cl b = insert j ((S ∩ block cl b).erase i) := by
      ext x; simp only [mem_inter, mem_insert, mem_erase, block, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h | ⟨h1, h2⟩, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact ⟨Or.inl h, by rw [h, ← hc, hb]⟩
        · exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    rw [this, card_insert_of_notMem hjB, card_erase_of_mem hiB]
    have : 0 < (S ∩ block cl b).card := card_pos.mpr ⟨i, hiB⟩
    omega
  · have hb2 : cl j ≠ b := by rw [← hc]; exact hb
    congr 1
    ext x; simp only [mem_inter, mem_insert, mem_erase, block, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h | ⟨h1, h2⟩, h3⟩
      · subst h; exact absurd h3 hb2
      · exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨Or.inr ⟨fun h => hb (h ▸ h3), h2⟩, h3⟩

theorem main {n K : ℕ} (p : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (L : ℝ)
    (cl : Fin n → Fin K) (ε : Fin K → ℝ)
    (hL : LipschitzCompetency L p f) (hgap : HasCompetencyGaps p cl ε) (S' : Finset (Fin n)) :
    ∀ (k : ℕ) (S : Finset (Fin n)), (S \ S').card = k →
      (∀ a, (S ∩ block cl a).card = (S' ∩ block cl a).card) →
      |f S - f S'| ≤ L * ∑ x ∈ S \ S', ε (cl x) := by
  intro k
  induction k with
  | zero =>
    intro S hk hprof
    have h0 : S \ S' = ∅ := card_eq_zero.mp hk
    have hsub : S ⊆ S' := sdiff_eq_empty_iff_subset.mp h0
    have hfib : ∀ T : Finset (Fin n), T.card = ∑ a, (T ∩ block cl a).card := fun T => by
      rw [card_eq_sum_card_fiberwise (f := cl) (t := univ) (fun x _ => mem_univ _)]
      refine sum_congr rfl (fun a _ => ?_)
      congr 1; ext x; simp [block]
    have hc : S.card = S'.card := by rw [hfib S, hfib S']; exact sum_congr rfl (fun a _ => hprof a)
    have : S = S' := eq_of_subset_of_card_le hsub hc.ge
    subst this; simp [h0]
  | succ k ih =>
    intro S hk hprof
    obtain ⟨i, hi⟩ : (S \ S').Nonempty := by rw [← card_pos]; omega
    rw [mem_sdiff] at hi
    set a := cl i
    have hsub : ¬ (S' ∩ block cl a ⊆ S ∩ block cl a) := by
      intro hsub
      have := eq_of_subset_of_card_le hsub (by rw [hprof a])
      have hiB : i ∈ S ∩ block cl a := by simp [block, hi.1, a]
      rw [← this] at hiB
      exact hi.2 (mem_inter.mp hiB).1
    obtain ⟨j, hj1, hj2⟩ := not_subset.mp hsub
    simp only [mem_inter, block, mem_filter, mem_univ, true_and, not_and] at hj1 hj2
    have hjS : j ∉ S := fun h => hj2 h hj1.2
    have hc : cl i = cl j := hj1.2.symm
    set S₁ := insert j (S.erase i) with hS₁
    have hdiff : S₁ \ S' = (S \ S').erase i := by
      ext x; simp only [hS₁, mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨h | ⟨h1, h2⟩, h3⟩
        · exact absurd (h ▸ hj1.1) h3
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    have hcard : (S₁ \ S').card = k := by
      rw [hdiff, card_erase_of_mem (mem_sdiff.mpr hi)]; omega
    have hprof1 : ∀ b, (S₁ ∩ block cl b).card = (S' ∩ block cl b).card := fun b =>
      (swap_prof cl S i j hi.1 hjS hc b).trans (hprof b)
    have h1 := ih S₁ hcard hprof1
    have hij : i ≠ j := fun h => hjS (h ▸ hi.1)
    have hstep : |f S - f S₁| ≤ L * ε (cl i) := by
      have := hL.2 i j hij (S.erase i) (by simp) (by simp [hjS])
      have e1 : insert i (S.erase i) = S := insert_erase hi.1
      rw [e1] at this
      refine this.trans ?_
      apply mul_le_mul_of_nonneg_left _ hL.1
      exact (hgap i j hc)
    have hsum : ∑ x ∈ S \ S', ε (cl x) = ε (cl i) + ∑ x ∈ (S \ S').erase i, ε (cl x) :=
      (add_sum_erase _ _ (mem_sdiff.mpr hi)).symm
    rw [hsum]
    rw [hdiff] at h1
    calc |f S - f S'| = |(f S - f S₁) + (f S₁ - f S')| := by ring_nf
      _ ≤ |f S - f S₁| + |f S₁ - f S'| := abs_add_le _ _
      _ ≤ L * ε (cl i) + L * ∑ x ∈ (S \ S').erase i, ε (cl x) := add_le_add hstep h1
      _ = _ := by ring

theorem chk_lemma_B_5 {n K : ℕ} (p : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (L : ℝ)
    (cl : Fin n → Fin K) (ε : Fin K → ℝ)
    (hL : LipschitzCompetency L p f) (hε : ∀ a, 0 ≤ ε a)
    (hgap : HasCompetencyGaps p cl ε) (S S' : Finset (Fin n))
    (hprof : ∀ a, (S ∩ block cl a).card = (S' ∩ block cl a).card) :
    |f S - f S'| ≤ L * ∑ a, ((S ∩ block cl a).card : ℝ) * ε a := by
  have h1 := main p f L cl ε hL hgap S' _ S rfl hprof
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL.1)
  have h2 : ∑ x ∈ S \ S', ε (cl x) ≤ ∑ x ∈ S, ε (cl x) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => hε _)
  refine h2.trans (le_of_eq ?_)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := univ) (g := cl) (fun x _ => mem_univ _)]
  refine sum_congr rfl (fun a _ => ?_)
  have : (S ∩ block cl a) = S.filter (fun x => cl x = a) := by ext x; simp [block]
  rw [this, sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])]
  simp

end ARGFContract.Dev.B5
end

theorem solution : type_of% @ARGFContract.Dev.B5.chk_lemma_B_5 := @ARGFContract.Dev.B5.chk_lemma_B_5
