-- Prove2me | solution 1 for OrderedExperts.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:36:11.423483+00:00
-- url     : https://prove2.me/submissions/15d83850-1dfc-42cf-8dc3-1fda698ae7ce

import Definitions.hex_94.hex_4a.Def_OrderedExperts_genEst
open Finset

open OrderedExperts

theorem solution (m : ℕ) (P : ℕ → ℕ → ℝ) (hP : ∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, 0 ≤ P a b)
    (hP1 : ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, P a b = 1)
    (φ : ℕ → ℕ → ℕ → ℝ) (hφ : ∀ j a b, 0 ≤ φ j a b) (g : ℕ → ℝ)
    (hsupp0 : ∀ j ∈ Icc 1 m, ∀ a ∈ Icc 1 m, 0 < φ j 0 a → 0 < revAnchor m P a)
    (hsuppI : ∀ j ∈ Icc 1 m, ∀ a ∈ Icc 1 m, ∀ b ∈ Ioc a m, 0 < φ j a b → 0 < revInterval P a b)
    (hflow : ∀ j ∈ Icc 1 m, g j = ∑ a ∈ Icc 1 m, φ j 0 a * g a +
      ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m, φ j a b * (g b - g a))
    (π : ℕ → ℝ) (hπ : ∀ j ∈ Icc 1 m, 0 ≤ π j) :
    ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * genEst m P φ g A B j ^ 2 ≤
      2 * (∑ a ∈ (Icc 1 m).filter (fun a => 0 < revAnchor m P a),
            g a ^ 2 / revAnchor m P a * ∑ j ∈ Icc 1 m, π j * φ j 0 a ^ 2 +
          ∑ a ∈ Icc 1 m, ∑ b ∈ (Ioc a m).filter (fun b => 0 < revInterval P a b),
            (g b - g a) ^ 2 / revInterval P a b * ∑ j ∈ Icc 1 m, π j * φ j a b ^ 2) := by
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℕ → ℕ → ℝ, ∀ A j, F1 A j =
      (if 0 < revAnchor m P A then φ j 0 A / revAnchor m P A * g A else 0) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℕ → ℕ → ℕ → ℝ, ∀ A B j, F2 A B j =
      (if A ≠ B ∧ 0 < revInterval P (min A B) (max A B) then
        φ j (min A B) (max A B) / revInterval P (min A B) (max A B) *
          (g (max A B) - g (min A B))
      else 0) := ⟨_, fun _ _ _ => rfl⟩
  have hgen : ∀ A B j, genEst m P φ g A B j = F1 A j + F2 A B j := by
    intro A B j
    rw [hF1, hF2]
    rfl
  have stepa : ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m,
        P A B * ∑ j ∈ Icc 1 m, π j * genEst m P φ g A B j ^ 2 ≤
      2 * (∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * F1 A j ^ 2 +
        ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * F2 A B j ^ 2) := by
    rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro A hA
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro B hB
    have h1 : ∑ j ∈ Icc 1 m, π j * genEst m P φ g A B j ^ 2 ≤
        2 * ∑ j ∈ Icc 1 m, π j * F1 A j ^ 2 + 2 * ∑ j ∈ Icc 1 m, π j * F2 A B j ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j hj
      rw [hgen]
      nlinarith [hπ j hj, mul_nonneg (hπ j hj) (sq_nonneg (F1 A j - F2 A B j))]
    calc P A B * ∑ j ∈ Icc 1 m, π j * genEst m P φ g A B j ^ 2
        ≤ P A B * (2 * ∑ j ∈ Icc 1 m, π j * F1 A j ^ 2 +
            2 * ∑ j ∈ Icc 1 m, π j * F2 A B j ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (hP A hA B hB)
      _ = _ := by ring
  have hX : ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * F1 A j ^ 2 =
      ∑ a ∈ (Icc 1 m).filter (fun a => 0 < revAnchor m P a),
        g a ^ 2 / revAnchor m P a * ∑ j ∈ Icc 1 m, π j * φ j 0 a ^ 2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro A hA
    rw [← sum_mul]
    have hR : ∑ b ∈ Icc 1 m, P A b = revAnchor m P A := rfl
    rw [hR]
    by_cases h : 0 < revAnchor m P A
    · rw [if_pos h]
      simp only [hF1, if_pos h]
      have hne := h.ne'
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      first
        | (field_simp; ring)
        | field_simp
    · rw [if_neg h]
      simp only [hF1, if_neg h]
      simp
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ A B, T A B =
      P A B * ∑ j ∈ Icc 1 m, π j * F2 A B j ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hTAA : ∀ A, T A A = 0 := by
    intro A
    have hc : ¬ (A ≠ A ∧ 0 < revInterval P (min A A) (max A A)) := fun h => h.1 rfl
    rw [hT]
    simp only [hF2, if_neg hc]
    simp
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
  have hpair : ∀ a ∈ Icc 1 m, ∀ b ∈ Ioc a m, T a b + T b a =
      if 0 < revInterval P a b then
        (g b - g a) ^ 2 / revInterval P a b * ∑ j ∈ Icc 1 m, π j * φ j a b ^ 2
      else 0 := by
    intro a ha b hb
    have hab : a < b := (mem_Ioc.mp hb).1
    rw [hT, hT]
    simp only [hF2, min_eq_left hab.le, max_eq_right hab.le, min_eq_right hab.le,
      max_eq_left hab.le]
    by_cases hI : 0 < revInterval P a b
    · have c1 : a ≠ b ∧ 0 < revInterval P a b := ⟨hab.ne, hI⟩
      have c2 : b ≠ a ∧ 0 < revInterval P a b := ⟨hab.ne', hI⟩
      simp only [if_pos c1, if_pos c2, if_pos hI]
      rw [← add_mul]
      have e : P a b + P b a = revInterval P a b := rfl
      rw [e]
      have hne := hI.ne'
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      first
        | (field_simp; ring)
        | field_simp
    · have c1 : ¬ (a ≠ b ∧ 0 < revInterval P a b) := fun h => hI h.2
      have c2 : ¬ (b ≠ a ∧ 0 < revInterval P a b) := fun h => hI h.2
      simp only [if_neg c1, if_neg c2, if_neg hI]
      simp
  have hY : ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * F2 A B j ^ 2 =
      ∑ a ∈ Icc 1 m, ∑ b ∈ (Ioc a m).filter (fun b => 0 < revInterval P a b),
        (g b - g a) ^ 2 / revInterval P a b * ∑ j ∈ Icc 1 m, π j * φ j a b ^ 2 := by
    have h0 : ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * F2 A B j ^ 2 =
        ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, T A B :=
      sum_congr rfl (fun A _ => sum_congr rfl (fun B _ => (hT A B).symm))
    rw [h0, sum_congr rfl hrow, sum_add_distrib, hswap, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    rw [← sum_add_distrib, sum_filter]
    apply sum_congr rfl
    intro b hb
    rw [add_comm]
    exact hpair a ha b hb
  calc ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * genEst m P φ g A B j ^ 2
      ≤ 2 * (∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * F1 A j ^ 2 +
        ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * F2 A B j ^ 2) := stepa
    _ = _ := by rw [hX, hY]
