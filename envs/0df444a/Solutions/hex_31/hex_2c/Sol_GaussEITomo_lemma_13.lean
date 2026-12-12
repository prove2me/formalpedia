-- Prove2me | solution 1 for GaussEITomo.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T17:41:00.030525+00:00
-- url     : https://prove2.me/submissions/0ea06c37-7b72-45e6-9c53-bfceebca6a46

import Mathlib

theorem solution (a : ℕ → ℝ) (hpos : ∀ k, 0 < a k)
    (hrec : ∀ k, a (k + 1) ≤ Real.sqrt (5 / 3 + 2 / 3 * a k)) :
    (∀ k : ℕ, 2 ≤ a k → a k ≤ Real.sqrt (7 / 3) * a 0 ^ ((1 : ℝ) / 2 ^ k)) ∧
    (∀ k : ℕ, 1 < a 0 → Real.logb 2 (Real.logb 2 (a 0)) < k →
      (k = 1 → a 0 ≤ 7 / 2) → (k = 2 → a 0 ≤ 127 / 8) → a k ≤ 2) ∧
    (a 0 ≤ 10 ^ 300 → a 10 ≤ 2) := by
  have hsq : ∀ k, a (k+1) ^ 2 ≤ 5 / 3 + 2 / 3 * a k := by
    intro k
    have h1 := hrec k
    have h0 := hpos k
    have h2 : 0 ≤ 5 / 3 + 2 / 3 * a k := by linarith
    calc a (k+1) ^ 2 ≤ (Real.sqrt (5 / 3 + 2 / 3 * a k)) ^ 2 :=
          pow_le_pow_left₀ (hpos _).le h1 2
      _ = _ := Real.sq_sqrt h2
  have hlt : ∀ k, a k < 2 → a (k+1) < 2 := by
    intro k hk
    have := hsq k
    nlinarith [hpos (k+1)]
  have hge : ∀ k, 2 ≤ a (k+1) → 2 ≤ a k := by
    intro k h
    by_contra hc
    exact absurd (hlt k (not_le.mp hc)) (not_lt.mpr h)
  have hge' : ∀ k, 2 ≤ a (k+1) → a (k+1) ^ 2 ≤ 3 / 2 * a k := by
    intro k h
    have := hsq k
    have := hge k h
    nlinarith
  have key : ∀ k, 2 ≤ a k → a k ≤ 3 / 2 * a 0 ^ ((1 : ℝ) / 2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro h
      simp only [pow_zero, div_one, Real.rpow_one]
      linarith [hpos 0]
    | succ k ih =>
      intro h
      have h1 := hge' k h
      have h2 := ih (hge k h)
      have h0 : 0 < a 0 := hpos 0
      have hp : 0 < a 0 ^ ((1 : ℝ) / 2 ^ (k+1)) := Real.rpow_pos_of_pos h0 _
      have hpp : (a 0 ^ ((1 : ℝ) / 2 ^ (k+1))) ^ 2 = a 0 ^ ((1 : ℝ) / 2 ^ k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        congr 1
        rw [pow_succ]; push_cast; field_simp
      have : a (k+1) ^ 2 ≤ (3/2 * a 0 ^ ((1 : ℝ) / 2 ^ (k+1))) ^ 2 := by
        rw [mul_pow, hpp]; nlinarith
      exact (pow_le_pow_iff_left₀ (hpos _).le (by positivity) two_ne_zero).mp this
  have desc : ∀ m j, a j ≤ 2 ^ (2 ^ (m + 3)) → a (j + m + 1) ≤ 127 / 8 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have := hsq j
      have := hpos (j+1)
      norm_num at hj ⊢
      nlinarith
    | succ m ih =>
      intro j hj
      have h := hsq j
      have hN : (256:ℝ) ≤ 2 ^ (2 ^ (m + 3)) := by
        calc (256:ℝ) = 2 ^ (2^3) := by norm_num
          _ ≤ 2 ^ (2 ^ (m+3)) := pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hN2 : (2:ℝ) ^ (2 ^ (m + 1 + 3)) = (2 ^ (2 ^ (m + 3))) ^ 2 := by
        rw [← pow_mul]; congr 1
      rw [hN2] at hj
      have : a (j+1) ≤ 2 ^ (2 ^ (m + 3)) := by
        have hh : a (j+1) ^ 2 ≤ (2 ^ (2 ^ (m + 3)) : ℝ) ^ 2 := by nlinarith
        exact (pow_le_pow_iff_left₀ (hpos _).le (by positivity) two_ne_zero).mp hh
      have := ih (j+1) this
      have e : j + 1 + m + 1 = j + (m + 1) + 1 := by ring
      rwa [e] at this
  have big : ∀ k, 3 ≤ k → a 0 ≤ 2 ^ (2 ^ k) → a k ≤ 2 := by
    intro k hk h0
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have h := desc m 0 h0
    have e : (0 + m + 1) = m + 1 := by ring
    rw [e] at h
    have s1 := hsq (m+1)
    have s2 := hsq (m+2)
    have := hpos (m+2)
    have := hpos (m+3)
    have h3 : a (m+2) ≤ 7/2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h1 := key k hk
    have h0 : 0 ≤ a 0 ^ ((1 : ℝ) / 2 ^ k) := Real.rpow_nonneg (hpos 0).le _
    have : (3/2 : ℝ) ≤ Real.sqrt (7/3) := by
      apply Real.le_sqrt_of_sq_le; norm_num
    nlinarith
  · intro k h1 hk e1 e2
    have hl : 0 < Real.logb 2 (a 0) := Real.logb_pos (by norm_num) h1
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k
      · have : Real.logb 2 (a 0) < 1 := by
          have := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) hl).mp (by simpa using hk)
          simpa using this
        have : a 0 < 2 := by
          have := (Real.logb_lt_iff_lt_rpow (by norm_num) (hpos 0)).mp this
          simpa using this
        simpa using this.le
      · have := e1 rfl
        have := hsq 0
        nlinarith [hpos 1]
      · have := e2 rfl
        have s0 := hsq 0
        have s1 := hsq 1
        have := hpos 1
        have := hpos 2
        have : a 1 ≤ 7/2 := by nlinarith
        nlinarith
    · apply big k h
      have h2 := (Real.logb_lt_iff_lt_rpow (by norm_num) hl).mp hk
      have h3 := (Real.logb_lt_iff_lt_rpow (by norm_num) (hpos 0)).mp
        (by simpa using h2 : Real.logb 2 (a 0) < (2:ℝ) ^ (k:ℝ))
      have h4 : (2:ℝ) ^ ((2:ℝ) ^ (k:ℝ)) = 2 ^ (2 ^ k) := by
        rw [Real.rpow_natCast]; norm_cast
      rw [← h4]; exact h3.le
  · intro h
    apply big 10 (by norm_num)
    refine h.trans ?_
    have : (10:ℕ)^300 ≤ 2^(2^10) := Nat.le_of_ble_eq_true (by decide +kernel)
    exact_mod_cast this
