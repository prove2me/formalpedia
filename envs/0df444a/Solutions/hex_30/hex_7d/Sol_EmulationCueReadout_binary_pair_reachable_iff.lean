-- Prove2me | solution 1 for EmulationCueReadout.binary_pair_reachable_iff
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:36:36.662524+00:00
-- url     : https://prove2.me/submissions/85865c64-2cdd-4175-a68e-17317022d978

import Mathlib

open scoped BigOperators

theorem solution (n : Nat) (first second : Fin n → Bool)
    (cap : Fin n → ℝ) (hc : ∀ j, 0 ≤ cap j) (s t : ℝ) :
    let same := ∑ j ∈ Finset.univ.filter (fun j => first j = second j), cap j
    let diff := ∑ j ∈ Finset.univ.filter (fun j => first j ≠ second j), cap j
    (∃ change : Fin n → ℝ, (∀ j, |change j| ≤ cap j) ∧
      (∑ j, if first j = true then change j else -(change j)) = s ∧
      (∑ j, if second j = true then change j else -(change j)) = t) ↔
    |s + t| ≤ 2 * same ∧ |s - t| ≤ 2 * diff := by
  intro same diff
  have hsame : same = ∑ j, if first j = second j then cap j else 0 := by
    simp only [same, Finset.sum_filter]
  have hdiff : diff = ∑ j, if first j = second j then 0 else cap j := by
    simp only [diff, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : first j = second j <;> simp [h]
  have hsame0 : 0 ≤ same := Finset.sum_nonneg (fun j _ => hc j)
  have hdiff0 : 0 ≤ diff := Finset.sum_nonneg (fun j _ => hc j)
  constructor
  · rintro ⟨c, hcb, hs, ht⟩
    have e1 : s + t = 2 * ∑ j, (if first j = second j then
        (if first j = true then c j else -(c j)) else 0) := by
      rw [← hs, ← ht, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      cases h1 : first j <;> cases h2 : second j <;> simp <;> ring
    have e2 : s - t = 2 * ∑ j, (if first j = second j then 0 else
        (if first j = true then c j else -(c j))) := by
      rw [← hs, ← ht, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      cases h1 : first j <;> cases h2 : second j <;> simp <;> ring
    constructor
    · rw [e1, abs_mul, abs_two]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [hsame]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases h : first j = second j
      · simp only [h, if_true]
        split_ifs
        · exact hcb j
        · rw [abs_neg]; exact hcb j
      · simp [h]
    · rw [e2, abs_mul, abs_two]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases h : first j = second j
      · simp [h]
      · simp only [h, if_false]
        split_ifs
        · exact hcb j
        · rw [abs_neg]; exact hcb j
  · rintro ⟨h1, h2⟩
    set a := (s + t) / 2 with ha
    set b := (s - t) / 2 with hb
    have ha' : |a| ≤ same := by
      rw [ha, abs_div, abs_two]; linarith
    have hb' : |b| ≤ diff := by
      rw [hb, abs_div, abs_two]; linarith
    set l := a / same with hl
    set m := b / diff with hm
    have hl1 : |l| ≤ 1 := by
      rcases eq_or_lt_of_le hsame0 with h0 | h0
      · rw [hl, ← h0, div_zero, abs_zero]; norm_num
      · rw [hl, abs_div, abs_of_pos h0, div_le_one h0]; exact ha'
    have hm1 : |m| ≤ 1 := by
      rcases eq_or_lt_of_le hdiff0 with h0 | h0
      · rw [hm, ← h0, div_zero, abs_zero]; norm_num
      · rw [hm, abs_div, abs_of_pos h0, div_le_one h0]; exact hb'
    have hla : same * l = a := by
      rcases eq_or_lt_of_le hsame0 with h0 | h0
      · have : |a| ≤ 0 := by rw [h0]; exact ha'
        have ha0 : a = 0 := abs_nonpos_iff.mp this
        rw [ha0, ← h0]; ring
      · rw [hl]; field_simp
    have hmb : diff * m = b := by
      rcases eq_or_lt_of_le hdiff0 with h0 | h0
      · have : |b| ≤ 0 := by rw [h0]; exact hb'
        have hb0 : b = 0 := abs_nonpos_iff.mp this
        rw [hb0, ← h0]; ring
      · rw [hm]; field_simp
    refine ⟨fun j => (if first j = true then 1 else -1) * cap j *
      (if first j = second j then l else m), ?_, ?_, ?_⟩
    · intro j
      rw [abs_mul, abs_mul, abs_of_nonneg (hc j)]
      have hs1 : |(if first j = true then (1:ℝ) else -1)| = 1 := by
        split_ifs <;> simp
      rw [hs1, one_mul]
      calc cap j * |if first j = second j then l else m| ≤ cap j * 1 := by
            apply mul_le_mul_of_nonneg_left _ (hc j)
            split_ifs
            · exact hl1
            · exact hm1
        _ = cap j := mul_one _
    · have : (∑ j, if first j = true then
          (if first j = true then (1:ℝ) else -1) * cap j * (if first j = second j then l else m)
          else -((if first j = true then (1:ℝ) else -1) * cap j * (if first j = second j then l else m)))
          = (∑ j, if first j = second j then cap j else 0) * l
            + (∑ j, if first j = second j then 0 else cap j) * m := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases h1 : first j <;> cases h2 : second j <;> simp
      rw [this, ← hsame, ← hdiff, hla, hmb, ha, hb]; ring
    · have : (∑ j, if second j = true then
          (if first j = true then (1:ℝ) else -1) * cap j * (if first j = second j then l else m)
          else -((if first j = true then (1:ℝ) else -1) * cap j * (if first j = second j then l else m)))
          = (∑ j, if first j = second j then cap j else 0) * l
            - (∑ j, if first j = second j then 0 else cap j) * m := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases h1 : first j <;> cases h2 : second j <;> simp
      rw [this, ← hsame, ← hdiff, hla, hmb, ha, hb]; ring
