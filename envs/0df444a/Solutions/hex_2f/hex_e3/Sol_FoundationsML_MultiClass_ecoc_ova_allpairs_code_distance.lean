-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_ova_allpairs_code_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:56:27.523865+00:00
-- url     : https://prove2.me/submissions/9888d642-65ad-4ade-970c-aebde92741f4

import Mathlib

lemma card_lt_pairs (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ a : Fin k, (∑ b : Fin k, if a < b then 1 else 0) = k - 1 - (a : ℕ) := by
    intro a
    rw [← Finset.card_filter, ← Fin.card_Ioi]
    congr 1
    ext b; simp
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun a => k - 1 - a) k, Nat.choose_two_right]
  have h2 : ∑ a ∈ Finset.range k, (k - 1 - a) = ∑ a ∈ Finset.range k, a := by
    have := Finset.sum_range_reflect (fun a => a) k
    simpa using this
  rw [h2, ← Finset.sum_range_id_mul_two, Nat.mul_div_cancel _ (by norm_num)]

theorem solution (k : ℕ) :
    (∀ r r' : Fin k, r ≠ r' →
      ∑ s : Fin k, (1 - (if r = s then (1 : ℝ) else -1) * (if r' = s then (1 : ℝ) else -1)) / 2
        = 2) ∧
    (∀ r r' : Fin k, r ≠ r' →
      ∑ s : {p : Fin k × Fin k // p.1 < p.2},
        (1 - (if r = s.1.1 then (1 : ℝ) else if r = s.1.2 then -1 else 0) *
          (if r' = s.1.1 then (1 : ℝ) else if r' = s.1.2 then -1 else 0)) / 2
        = ((k.choose 2 : ℕ) - 1 : ℝ) / 2 + 1) := by
  constructor
  · intro r r' hne
    have hpt : ∀ s : Fin k,
        (1 - (if r = s then (1 : ℝ) else -1) * (if r' = s then (1 : ℝ) else -1)) / 2 =
          (if r = s then 1 else 0) + (if r' = s then 1 else 0) := by
      intro s
      by_cases h1 : r = s <;> by_cases h2 : r' = s
      · exact absurd (h1.trans h2.symm) hne
      all_goals simp [h1, h2]; try norm_num
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    norm_num
  · intro r r' hne
    have key : ∀ (u v : Fin k) (huv : u < v), ∀ s : {p : Fin k × Fin k // p.1 < p.2},
        (1 - (if u = s.1.1 then (1 : ℝ) else if u = s.1.2 then -1 else 0) *
          (if v = s.1.1 then (1 : ℝ) else if v = s.1.2 then -1 else 0)) / 2 =
          1 / 2 + (1 / 2) * (if s = ⟨(u, v), huv⟩ then 1 else 0) ∧
        (1 - (if v = s.1.1 then (1 : ℝ) else if v = s.1.2 then -1 else 0) *
          (if u = s.1.1 then (1 : ℝ) else if u = s.1.2 then -1 else 0)) / 2 =
          1 / 2 + (1 / 2) * (if s = ⟨(u, v), huv⟩ then 1 else 0) := by
      intro u v huv s
      obtain ⟨⟨a, b⟩, hab⟩ := s
      simp only [Subtype.mk.injEq, Prod.mk.injEq]
      have hab2 : a < b := hab
      by_cases h1 : u = a <;> by_cases h2 : u = b <;> by_cases h3 : v = a <;>
        by_cases h4 : v = b <;> subst_vars <;>
        simp_all [ne_of_lt, ne_of_gt] <;> (try norm_num) <;>
        (try exact absurd (lt_trans huv hab) (lt_irrefl _)) <;>
        (try exact absurd (lt_trans hab huv) (lt_irrefl _)) <;>
        (try (intros; subst_vars; simp_all)) <;>
        (try exact fun h => h4 h.symm) <;> (try exact fun h => h1 h.symm)
    have hsum : ∀ (u v : Fin k) (h : u < v),
        ∑ s : {p : Fin k × Fin k // p.1 < p.2},
          (1 / 2 + (1 / 2) * (if s = ⟨(u, v), h⟩ then (1 : ℝ) else 0)) =
          ((k.choose 2 : ℕ) - 1 : ℝ) / 2 + 1 := by
      intro u v h
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
        Finset.sum_const, Finset.card_univ, card_lt_pairs, nsmul_eq_mul]
      ring
    rcases lt_or_gt_of_ne hne with h | h
    · rw [← hsum r r' h]
      exact Finset.sum_congr rfl fun s _ => (key r r' h s).1
    · rw [← hsum r' r h]
      exact Finset.sum_congr rfl fun s _ => (key r' r h s).2
