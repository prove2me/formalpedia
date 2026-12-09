-- Prove2me | solution 1 for Cycbp.ellE_arith
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:40:24.921101+00:00
-- url     : https://prove2.me/submissions/ce08e9c2-4876-4a81-9cdf-627a2d3cc0a9

import Definitions.hex_6a.hex_7c.Def_FMS1_Even_Lower_Ell

open Cycbp

theorem solution {n k : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * k ^ 3 ≤ n) :
    k ^ 2 ≤ ellE n k ∧ ellE n k + 3 ≤ n ∧ 2 ≤ rE n k ∧
      2 * ellE n k + k ^ 2 = (k - 1) ^ (rE n k - 1) + 5 * k - 5 := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have hb1 : 1 < b := by omega
  have hbsub : b + 1 - 1 = b := by omega
  have hbodd : b % 2 = 1 := by obtain ⟨m, hm⟩ := heven; omega
  have hsq2 : (b + 1) ^ 2 % 2 = 0 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, show (m + m) ^ 2 = 2 * (2 * m * m) by ring]
    omega
  have hcube : (b + 1) ^ 3 = (b + 1) * (b + 1) ^ 2 := by ring
  have hsq16 : 16 ≤ (b + 1) ^ 2 := by nlinarith
  have hcube16 : 16 * (b + 1) ≤ (b + 1) ^ 3 := by rw [hcube]; nlinarith
  have h5 : 5 * (b + 1) ≤ 2 * n + (b + 1) ^ 2 := by omega
  have hrdef : rE n (b + 1) = Nat.clog b (2 * n + (b + 1) ^ 2 - 5 * (b + 1)) := by
    simp only [rE, hbsub]
  have hA1 : 1 < 2 * n + (b + 1) ^ 2 - 5 * (b + 1) := by omega
  have hup := Nat.le_pow_clog hb1 (2 * n + (b + 1) ^ 2 - 5 * (b + 1))
  have hlow := Nat.pow_pred_clog_lt_self hb1 hA1
  have hr2 : 2 ≤ Nat.clog b (2 * n + (b + 1) ^ 2 - 5 * (b + 1)) :=
    (Nat.lt_clog_iff_pow_lt hb1).mpr (by rw [pow_one]; omega)
  rw [Nat.pred_eq_sub_one] at hlow
  have hellE : ellE n (b + 1) = (b ^ (rE n (b + 1) - 1) + 5 * (b + 1) - 5 - (b + 1) ^ 2) / 2 := by
    simp only [ellE, hbsub]
  rw [hellE, hbsub, hrdef]
  generalize Nat.clog b (2 * n + (b + 1) ^ 2 - 5 * (b + 1)) = r at hup hlow hr2 ⊢
  have hpow : b ^ r = b * b ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow] at hup
  have hPodd : b ^ (r - 1) % 2 = 1 := by
    rw [Nat.pow_mod, hbodd, Nat.one_pow]
  -- lower bound P ≥ 3k²
  have hP3 : 3 * (b + 1) ^ 2 ≤ b ^ (r - 1) := by
    by_contra h
    push Not at h
    have h1 : b * b ^ (r - 1) < b * (3 * (b + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left h (by omega)
    have h2 : 4 * (b + 1) ^ 3 + (b + 1) ^ 2 ≤ 2 * n + (b + 1) ^ 2 - 5 * (b + 1) + 5 * (b + 1) := by
      omega
    rw [hcube] at h2
    nlinarith
  generalize b ^ (r - 1) = P at hup hlow hPodd hP3 ⊢
  generalize (b + 1) ^ 2 = S at hsq2 hP3 hlow hup h5 hA1 ⊢
  refine ⟨by omega, by omega, hr2, by omega⟩
