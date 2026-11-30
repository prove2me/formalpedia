-- Prove2me | solution 1 for FoundationsML.MultiClass.binomial_lower_deviation_probability_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:59:25.852749+00:00
-- url     : https://prove2.me/submissions/a3a96f2e-7bb4-4b90-b212-2301ce7c36d3

import Mathlib
import Theorems.hex_c5.hex_4e.Thm_FoundationsML_MultiClass_binomial_central_probability_lower_bound_full_range

open Real Nat

theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 2 →
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (1 : ℝ) / 2 < (j : ℝ) / n + γ),
        (n.choose j : ℝ)) / 2 ^ n ≤
      1 - c / Real.sqrt n * Real.exp (-4 * n * γ ^ 2) := by
  obtain ⟨c₀, hc₀, hB⟩ := FoundationsML.MultiClass.binomial_central_probability_lower_bound_full_range
  refine ⟨min (c₀ / 256) (Real.exp (-4)), lt_min (by positivity) (Real.exp_pos _), ?_⟩
  intro n hn γ hγ0 hγ1
  set c := min (c₀ / 256) (Real.exp (-4)) with hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  set a : ℝ := n * (1 / 2 - γ) with ha
  have ha0 : 0 ≤ a := by rw [ha]; apply mul_nonneg hn'.le; linarith
  set k := ⌊a⌋₊ with hk
  have hk1 : (k : ℝ) ≤ a := Nat.floor_le ha0
  have hk2 : a < k + 1 := Nat.lt_floor_add_one a
  have hkn : k < n := by
    have : (k : ℝ) < n := by
      calc (k : ℝ) ≤ a := hk1
        _ < n := by rw [ha]; nlinarith
    exact_mod_cast this
  -- the probability is at most `1 - C(n,k)/2^n`
  have hsum : ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (1 : ℝ) / 2 < (j : ℝ) / n + γ),
      (n.choose j : ℝ) ≤ 2 ^ n - n.choose k := by
    have hsub : (Finset.range (n + 1)).filter (fun j : ℕ => (1 : ℝ) / 2 < (j : ℝ) / n + γ) ⊆
        (Finset.range (n + 1)).erase k := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, hj.1⟩
      rintro rfl
      have : (k : ℝ) / n + γ ≤ 1 / 2 := by
        rw [div_add' _ _ _ hn'.ne', div_le_iff₀ hn']
        rw [ha] at hk1; linarith
      linarith [hj.2]
    have htot : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) = 2 ^ n := by
      have := Nat.sum_range_choose n
      exact_mod_cast this
    have hkmem : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have hsplit := Finset.add_sum_erase (Finset.range (n + 1)) (fun j => (n.choose j : ℝ)) hkmem
    calc _ ≤ ∑ j ∈ (Finset.range (n + 1)).erase k, (n.choose j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 2 ^ n - n.choose k := by linarith
  -- lower bound on `C(n,k)/2^n`
  have hlow : c / Real.sqrt n * Real.exp (-4 * n * γ ^ 2) ≤ (n.choose k : ℝ) / 2 ^ n := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · -- `k = 0`: then `2γ > 1 - 2/n`
      rw [hk0, Nat.choose_zero_right, Nat.cast_one]
      rw [hk0, Nat.cast_zero, zero_add, ha] at hk2
      have h4 : (n : ℝ) - 4 ≤ 4 * n * γ ^ 2 := by
        have h2g : 1 - 2 / (n : ℝ) < 2 * γ := by
          have h' : (1 - 2 * γ) * n < 2 := by nlinarith
          have : 1 - 2 * γ < 2 / n := by rw [lt_div_iff₀ hn']; exact h'
          linarith
        rcases le_or_gt (1 - 2 / (n : ℝ)) 0 with hneg | hpos
        · have : (n : ℝ) ≤ 2 := by
            rw [sub_nonpos, le_div_iff₀ hn'] at hneg; linarith
          nlinarith [sq_nonneg γ]
        · have hsq' : (1 - 2 / (n : ℝ)) ^ 2 ≤ (2 * γ) ^ 2 := pow_le_pow_left₀ hpos.le h2g.le 2
          have e : (n : ℝ) * (1 - 2 / n) ^ 2 = n - 4 + 4 / n := by field_simp; ring
          have : 0 ≤ 4 / (n : ℝ) := by positivity
          nlinarith
      have hexp : Real.exp (-4 * n * γ ^ 2) ≤ Real.exp 4 * (1 / 2) ^ n := by
        have h1 : Real.exp (-4 * n * γ ^ 2) ≤ Real.exp (4 - n) := Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (-(n : ℝ)) ≤ (1 / 2) ^ n := by
          rw [show -(n : ℝ) = n * (-1) by ring, Real.exp_nat_mul]
          apply pow_le_pow_left₀ (Real.exp_pos _).le
          have := Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          norm_num; linarith
        calc Real.exp (-4 * n * γ ^ 2) ≤ Real.exp (4 - n) := h1
          _ = Real.exp 4 * Real.exp (-(n : ℝ)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp 4 * (1 / 2) ^ n := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      have hc4 : c ≤ Real.exp (-4) := min_le_right _ _
      have hcpos : 0 < c := lt_min (by positivity) (Real.exp_pos _)
      calc c / Real.sqrt n * Real.exp (-4 * n * γ ^ 2) ≤ c * Real.exp (-4 * n * γ ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact div_le_self hcpos.le hsq1
        _ ≤ Real.exp (-4) * (Real.exp 4 * (1 / 2) ^ n) :=
            mul_le_mul hc4 hexp (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 / 2 ^ n := by
            rw [← mul_assoc, ← Real.exp_add, one_div_pow]; norm_num
    · -- `0 < k < n`: use the Gaussian lower bound
      have hb := hB n k hk0 hkn
      set x : ℝ := 1 - 2 * (k : ℝ) / n with hx
      have hx0 : 2 * γ ≤ x := by
        rw [hx, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hn']
        rw [ha] at hk1; linarith
      have hx1 : x < 2 * γ + 2 / n := by
        rw [hx, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add']
        rw [ha] at hk2
        have : 1 - (2 * γ + 2 / n) = (2 * (n * (1 / 2 - γ)) - 2) / n := by field_simp; ring
        rw [this, div_lt_div_iff_of_pos_right hn']; linarith
      have hnx : (n : ℝ) * x ^ 2 ≤ 4 * n * γ ^ 2 + 8 := by
        have hxx : x ^ 2 ≤ (2 * γ + 2 / n) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hx1.le 2
        have e : (n : ℝ) * (2 * γ + 2 / n) ^ 2 = 4 * n * γ ^ 2 + 8 * γ + 4 / n := by
          field_simp; ring
        have h4n : 4 / (n : ℝ) ≤ 4 := by
          rw [div_le_iff₀ hn']; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        nlinarith
      have h2 : Real.exp (-4 * n * γ ^ 2) / 256 ≤ (2 : ℝ) ^ (-(n : ℝ) * x ^ 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9; linarith
        have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have e8 : Real.exp (8 * Real.log 2) = 256 := by
          rw [show (8 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 8) by rw [Real.log_pow]; norm_num,
            Real.exp_log (by norm_num)]
          norm_num
        calc Real.exp (-4 * n * γ ^ 2) / 256 = Real.exp (-4 * n * γ ^ 2 - 8 * Real.log 2) := by
              rw [Real.exp_sub, e8]
          _ ≤ Real.exp (Real.log 2 * (-(n : ℝ) * x ^ 2)) := by
              apply Real.exp_le_exp.2
              have : 0 ≤ (n : ℝ) * γ ^ 2 := by positivity
              nlinarith
      have hcc : c ≤ c₀ / 256 := min_le_left _ _
      have hcpos : 0 < c := lt_min (by positivity) (Real.exp_pos _)
      calc c / Real.sqrt n * Real.exp (-4 * n * γ ^ 2)
          ≤ c₀ / 256 / Real.sqrt n * Real.exp (-4 * n * γ ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact div_le_div_of_nonneg_right hcc hsq.le
        _ = c₀ / Real.sqrt n * (Real.exp (-4 * n * γ ^ 2) / 256) := by ring
        _ ≤ c₀ / Real.sqrt n * (2 : ℝ) ^ (-(n : ℝ) * x ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := hb
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2n]
  have := mul_le_mul_of_nonneg_right hlow h2n.le
  rw [div_mul_cancel₀ _ h2n.ne'] at this
  nlinarith [hsum]
