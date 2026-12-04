-- Prove2me | solution 1 for OrderedExperts.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:32:15.949932+00:00
-- url     : https://prove2.me/submissions/3b6a4cd0-1fc6-43ac-a44c-1b15ec0e216d

import Definitions.hex_94.hex_4a.Def_OrderedExperts_genEst
open Finset

open OrderedExperts

theorem solution (m : ℕ) (P : ℕ → ℕ → ℝ) (hP : ∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, 0 ≤ P a b)
    (hP1 : ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, P a b = 1)
    (φ : ℕ → ℕ → ℕ → ℝ) (hφ : ∀ j a b, 0 ≤ φ j a b) (g : ℕ → ℝ) (j : ℕ) (hj : j ∈ Icc 1 m)
    (hsupp0 : ∀ a ∈ Icc 1 m, 0 < φ j 0 a → 0 < revAnchor m P a)
    (hsuppI : ∀ a ∈ Icc 1 m, ∀ b ∈ Ioc a m, 0 < φ j a b → 0 < revInterval P a b)
    (hflow : g j = ∑ a ∈ Icc 1 m, φ j 0 a * g a +
      ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m, φ j a b * (g b - g a)) :
    ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * genEst m P φ g A B j = g j ∧
    ((∀ a ∈ Icc 1 m, 0 ≤ g a) → MonotoneOn g (Icc 1 m : Set ℕ) →
      ∀ A ∈ Icc 1 m, ∀ B ∈ Icc 1 m, 0 ≤ genEst m P φ g A B j) := by
  constructor
  · obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ A B, T A B = P A B *
        (if A ≠ B ∧ 0 < revInterval P (min A B) (max A B) then
          φ j (min A B) (max A B) / revInterval P (min A B) (max A B) *
            (g (max A B) - g (min A B))
        else 0) := ⟨_, fun _ _ => rfl⟩
    have hmain : ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * genEst m P φ g A B j =
        ∑ A ∈ Icc 1 m, revAnchor m P A *
          (if 0 < revAnchor m P A then φ j 0 A / revAnchor m P A * g A else 0) +
        ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, T A B := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro A _
      have hR : revAnchor m P A = ∑ b ∈ Icc 1 m, P A b := rfl
      rw [hR, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro B _
      rw [hT, ← hR]
      unfold genEst
      ring
    have hI1 : ∑ A ∈ Icc 1 m, revAnchor m P A *
          (if 0 < revAnchor m P A then φ j 0 A / revAnchor m P A * g A else 0) =
        ∑ a ∈ Icc 1 m, φ j 0 a * g a := by
      apply sum_congr rfl
      intro A hA
      by_cases h : 0 < revAnchor m P A
      · rw [if_pos h, ← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ h.ne']
      · rw [if_neg h, mul_zero]
        have h0 : φ j 0 A = 0 :=
          le_antisymm (not_lt.mp (fun h' => h (hsupp0 A hA h'))) (hφ j 0 A)
        rw [h0, zero_mul]
    have hTAA : ∀ A, T A A = 0 := by
      intro A
      rw [hT, if_neg (fun h => h.1 rfl), mul_zero]
    have hrow : ∀ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, T A B =
        ∑ B ∈ Ico 1 A, T A B + ∑ B ∈ Ioc A m, T A B := by
      intro A hA
      rw [mem_Icc] at hA
      have hI : Icc 1 m = Ico 1 A ∪ insert A (Ioc A m) := by
        ext r
        simp only [mem_Icc, mem_union, mem_Ico, mem_insert, mem_Ioc]
        omega
      have hd : Disjoint (Ico 1 A) (insert A (Ioc A m)) := by
        rw [disjoint_left]
        intro r h1 h2
        simp only [mem_Ico, mem_insert, mem_Ioc] at h1 h2
        omega
      rw [hI, sum_union hd, sum_insert (by simp), hTAA, zero_add]
    have hswap : ∑ A ∈ Icc 1 m, ∑ B ∈ Ico 1 A, T A B =
        ∑ B ∈ Icc 1 m, ∑ A ∈ Ioc B m, T A B := by
      apply sum_comm'
      intro A B
      simp only [mem_Icc, mem_Ico, mem_Ioc]
      omega
    have hpair : ∀ a ∈ Icc 1 m, ∀ b ∈ Ioc a m, T a b + T b a = φ j a b * (g b - g a) := by
      intro a ha b hb
      have hab : a < b := (mem_Ioc.mp hb).1
      rw [hT, hT, min_eq_left hab.le, max_eq_right hab.le, min_eq_right hab.le,
        max_eq_left hab.le]
      by_cases hI : 0 < revInterval P a b
      · rw [if_pos ⟨hab.ne, hI⟩, if_pos ⟨hab.ne', hI⟩, ← add_mul]
        have e : P a b + P b a = revInterval P a b := rfl
        rw [e, ← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hI.ne']
      · rw [if_neg (fun h => hI h.2), if_neg (fun h => hI h.2), mul_zero, mul_zero, add_zero]
        have h0 : φ j a b = 0 :=
          le_antisymm (not_lt.mp (fun h' => hI (hsuppI a ha b hb h'))) (hφ j a b)
        rw [h0, zero_mul]
    rw [hmain, hI1, sum_congr rfl hrow, sum_add_distrib, hswap, ← sum_add_distrib, hflow]
    congr 1
    apply sum_congr rfl
    intro a ha
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    rw [add_comm]
    exact hpair a ha b hb
  · intro hg0 hmono A hA B hB
    have hmin : min A B ∈ Icc 1 m := by
      rcases le_total A B with h' | h'
      · rw [min_eq_left h']; exact hA
      · rw [min_eq_right h']; exact hB
    have hmax : max A B ∈ Icc 1 m := by
      rcases le_total A B with h' | h'
      · rw [max_eq_right h']; exact hB
      · rw [max_eq_left h']; exact hA
    unfold genEst
    apply add_nonneg
    · split_ifs with h
      · exact mul_nonneg (div_nonneg (hφ _ _ _) h.le) (hg0 A hA)
      · exact le_rfl
    · split_ifs with h
      · exact mul_nonneg (div_nonneg (hφ _ _ _) h.2.le)
          (sub_nonneg.mpr (hmono (mem_coe.mpr hmin) (mem_coe.mpr hmax) min_le_max))
      · exact le_rfl
