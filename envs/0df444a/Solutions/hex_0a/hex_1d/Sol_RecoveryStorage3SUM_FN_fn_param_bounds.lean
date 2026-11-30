-- Prove2me | solution 1 for RecoveryStorage3SUM.FN.fn_param_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:18.892566+00:00
-- url     : https://prove2.me/submissions/aacd6a77-4461-4d35-9f7b-a4449d847907

import Mathlib
import Definitions.hex_53.hex_30.Def_RecoveryStorage3SUM_FN
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine

set_option autoImplicit false

namespace RS3_W5

lemma sq_add_le (a b : ℕ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

lemma ceil_facts (A B ell : ℕ) (hB : 1 ≤ B) (hell : ell = (A + B - 1) / B) :
    ell * B ≤ A + B - 1 ∧ A ≤ ell * B := by
  have h1 : (A + B - 1) / B * B ≤ A + B - 1 := Nat.div_mul_le_self _ _
  have h2 : A + B - 1 < (A + B - 1) / B * B + B := Nat.lt_div_mul_add (by omega)
  rw [← hell] at h1 h2
  generalize ell * B = E at *
  omega

lemma rainbow_nat (N T P Q Q2 l M0 t m ell : ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T) (hTN : T ≤ N)
    (hNP : N ≤ P) (hP2 : P ≤ 2 * N) (hPQ : P ≤ Q) (hQQ2 : Q ≤ 2 * Q2) (hNQ2 : N ≤ Q2)
    (hl1 : 1 ≤ l) (hM0 : M0 = P ^ 2 / (32 * Q)) (ht : t = Nat.sqrt (T * P / (Q * l)))
    (hm : m = M0 / t) (hell : ell = (8 * P * l + m * t - 1) / (m * t))
    (hR1 : 1 ≤ M0) (hR2 : 1 ≤ t) (hR3 : t ≤ M0) :
    1 ≤ m ∧ 1 ≤ ell ∧ m * t ≤ P ∧ 32 * (m * t) * Q ≤ P ^ 2 ∧ 8 * P * l ≤ ell * (m * t) ∧
      ell * t * t ≤ 1025 * T ∧ ell * m * t ≤ 16 * N * l + 2 * N ∧
      (ell * (m + t)) ^ 2 * T ≤ 8400000 * l ^ 3 * N * Q2 := by
  have hP1 : 1 ≤ P := by omega
  have hQ1 : 1 ≤ Q := by omega
  have hQl : 1 ≤ Q * l := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have R1 : M0 * (32 * Q) ≤ P ^ 2 := by rw [hM0]; exact Nat.div_mul_le_self _ _
  have R2 : P ^ 2 < (M0 + 1) * (32 * Q) := by
    have := Nat.lt_div_mul_add (a := P ^ 2) (b := 32 * Q) (by omega)
    rw [← hM0] at this; linarith
  have R3 : t * t * (Q * l) ≤ T * P := by
    have h1 : t * t ≤ T * P / (Q * l) := by rw [ht]; exact Nat.sqrt_le _
    calc t * t * (Q * l) ≤ T * P / (Q * l) * (Q * l) := Nat.mul_le_mul_right _ h1
      _ ≤ T * P := Nat.div_mul_le_self _ _
  have R4 : T * P < (t + 1) * (t + 1) * (Q * l) := by
    have h1 := Nat.lt_succ_sqrt (T * P / (Q * l))
    rw [← ht] at h1
    have h2 := Nat.lt_div_mul_add (a := T * P) (b := Q * l) (by omega)
    have h3 : T * P / (Q * l) + 1 ≤ (t + 1) * (t + 1) := h1
    calc T * P < T * P / (Q * l) * (Q * l) + Q * l := h2
      _ = (T * P / (Q * l) + 1) * (Q * l) := by ring
      _ ≤ (t + 1) * (t + 1) * (Q * l) := Nat.mul_le_mul_right _ h3
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.div_pos hR3 (by omega)
  have R5a : m * t ≤ M0 := by rw [hm]; exact Nat.div_mul_le_self _ _
  have R5b : M0 < m * t + t := by
    have := Nat.lt_div_mul_add (a := M0) (b := t) (by omega)
    rw [← hm] at this; exact this
  have hmt1 : 1 ≤ m * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have htmt : t ≤ m * t := Nat.le_mul_of_pos_left t hm1
  obtain ⟨R6a, R6b⟩ := ceil_facts (8 * P * l) (m * t) ell hmt1 hell
  have R6c : ell * (m * t) ≤ 8 * P * l + m * t := by omega
  have hM0P : M0 ≤ P := by
    have h1 : M0 * 32 * Q ≤ P * Q := by
      calc M0 * 32 * Q = M0 * (32 * Q) := by ring
        _ ≤ P ^ 2 := R1
        _ = P * P := by ring
        _ ≤ P * Q := Nat.mul_le_mul_left _ hPQ
    have := Nat.le_of_mul_le_mul_right h1 (by omega)
    omega
  have hmtP : m * t ≤ P := le_trans R5a hM0P
  have hA4 : 32 * (m * t) * Q ≤ P ^ 2 := by
    calc 32 * (m * t) * Q ≤ 32 * M0 * Q := by gcongr
      _ = M0 * (32 * Q) := by ring
      _ ≤ P ^ 2 := R1
  have hell1 : 1 ≤ ell := by
    by_contra h
    have : ell = 0 := by omega
    rw [this] at R6b
    have : 1 ≤ 8 * P * l := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  -- P^2 < 64 Q m t
  have s2 : P ^ 2 ≤ 64 * Q * (m * t) := by
    have h1 : M0 + 1 ≤ 2 * (m * t) := by omega
    calc P ^ 2 ≤ (M0 + 1) * (32 * Q) := R2.le
      _ ≤ 2 * (m * t) * (32 * Q) := Nat.mul_le_mul_right _ h1
      _ = 64 * Q * (m * t) := by ring
  have s3 : t * t ≤ T := by
    have h1 : t * t * (Q * l) ≤ T * (Q * l) := by
      calc t * t * (Q * l) ≤ T * P := R3
        _ ≤ T * (Q * l) := by
          apply Nat.mul_le_mul_left
          calc P ≤ Q := hPQ
            _ = Q * 1 := by ring
            _ ≤ Q * l := Nat.mul_le_mul_left _ hl1
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hmP : 0 < m * P ^ 2 := by positivity
  have hB1 : ell * t * t ≤ 1025 * T := by
    have key : ell * t * t * (m * P ^ 2) ≤ 1025 * T * (m * P ^ 2) := by
      calc ell * t * t * (m * P ^ 2) = (ell * (m * t)) * (t * P ^ 2) := by ring
        _ ≤ (8 * P * l + m * t) * (t * P ^ 2) := Nat.mul_le_mul_right _ R6c
        _ = 8 * P * l * t * P ^ 2 + m * (t * t) * P ^ 2 := by ring
        _ ≤ 8 * P * l * t * (64 * Q * (m * t)) + m * T * P ^ 2 := by gcongr
        _ = 512 * m * P * (t * t * (Q * l)) + m * T * P ^ 2 := by ring
        _ ≤ 512 * m * P * (T * P) + m * T * P ^ 2 := by gcongr
        _ = 513 * T * (m * P ^ 2) := by ring
        _ ≤ 1025 * T * (m * P ^ 2) := by gcongr; norm_num
    exact Nat.le_of_mul_le_mul_right key hmP
  have hB2 : ell * m * t ≤ 16 * N * l + 2 * N := by
    have h1 : ell * m * t = ell * (m * t) := by ring
    have h2 : 8 * P * l ≤ 16 * N * l := by
      calc 8 * P * l ≤ 8 * (2 * N) * l := by gcongr
        _ = 16 * N * l := by ring
    omega
  -- B3
  have hX : ell * m * t ≤ 9 * P * l := by
    have h1 : ell * m * t = ell * (m * t) := by ring
    have h2 : P ≤ P * l := Nat.le_mul_of_pos_right P hl1
    rw [h1]
    have : (9 * P * l : ℕ) = 8 * P * l + P * l := by ring
    rw [this]
    linarith
  have h4 : T * P ≤ 4 * (t * t) * (Q * l) := by
    have : (t + 1) * (t + 1) ≤ 4 * (t * t) := by
      have h2 : t + 1 ≤ 2 * t := by omega
      calc (t + 1) * (t + 1) ≤ (2 * t) * (2 * t) := Nat.mul_le_mul h2 h2
        _ = 4 * (t * t) := by ring
    calc T * P ≤ (t + 1) * (t + 1) * (Q * l) := R4.le
      _ ≤ 4 * (t * t) * (Q * l) := Nat.mul_le_mul_right _ this
  have hXm : (ell * m) ^ 2 * T ≤ 1296 * l ^ 3 * N * Q2 := by
    have key : (ell * m) ^ 2 * T * P ≤ (324 * l ^ 3 * Q * P) * P := by
      calc (ell * m) ^ 2 * T * P = (ell * m) ^ 2 * (T * P) := by ring
        _ ≤ (ell * m) ^ 2 * (4 * (t * t) * (Q * l)) := Nat.mul_le_mul_left _ h4
        _ = 4 * (ell * m * t) ^ 2 * (Q * l) := by ring
        _ ≤ 4 * (9 * P * l) ^ 2 * (Q * l) := by gcongr
        _ = (324 * l ^ 3 * Q * P) * P := by ring
    have k2 := Nat.le_of_mul_le_mul_right key (by omega)
    calc (ell * m) ^ 2 * T ≤ 324 * l ^ 3 * Q * P := k2
      _ ≤ 324 * l ^ 3 * (2 * Q2) * (2 * N) := by gcongr
      _ = 1296 * l ^ 3 * N * Q2 := by ring
  have hY1 : ell * t * P ≤ 512 * l * Q * t + t * P := by
    have key : ell * t * P * m ≤ (512 * l * Q * t + t * P) * m := by
      calc ell * t * P * m = ell * (m * t) * P := by ring
        _ ≤ (8 * P * l + m * t) * P := Nat.mul_le_mul_right _ R6c
        _ = 8 * l * P ^ 2 + m * t * P := by ring
        _ ≤ 8 * l * (64 * Q * (m * t)) + m * t * P := by gcongr
        _ = (512 * l * Q * t + t * P) * m := by ring
    exact Nat.le_of_mul_le_mul_right key (by omega)
  have hTT : T * T ≤ N * P := Nat.mul_le_mul hTN (le_trans hTN hNP)
  have hTT2 : T * T ≤ N * Q2 := Nat.mul_le_mul hTN (le_trans hTN hNQ2)
  have hYm : (ell * t) ^ 2 * T ≤ (1048576 * l + 2) * N * Q2 := by
    have ha : (512 * l * Q * t) ^ 2 * T ≤ 262144 * l * Q * N * P ^ 2 := by
      calc (512 * l * Q * t) ^ 2 * T = 262144 * l * Q * T * (t * t * (Q * l)) := by ring
        _ ≤ 262144 * l * Q * T * (T * P) := by gcongr
        _ = 262144 * l * Q * P * (T * T) := by ring
        _ ≤ 262144 * l * Q * P * (N * P) := by gcongr
        _ = 262144 * l * Q * N * P ^ 2 := by ring
    have hb : (t * P) ^ 2 * T ≤ N * Q2 * P ^ 2 := by
      calc (t * P) ^ 2 * T = (t * t) * T * P ^ 2 := by ring
        _ ≤ T * T * P ^ 2 := by gcongr
        _ ≤ N * Q2 * P ^ 2 := by gcongr
    have key : (ell * t) ^ 2 * T * P ^ 2 ≤ ((1048576 * l + 2) * N * Q2) * P ^ 2 := by
      calc (ell * t) ^ 2 * T * P ^ 2 = (ell * t * P) ^ 2 * T := by ring
        _ ≤ (512 * l * Q * t + t * P) ^ 2 * T := by gcongr
        _ ≤ (2 * (512 * l * Q * t) ^ 2 + 2 * (t * P) ^ 2) * T := by
          gcongr
          exact sq_add_le _ _
        _ = 2 * ((512 * l * Q * t) ^ 2 * T) + 2 * ((t * P) ^ 2 * T) := by ring
        _ ≤ 2 * (262144 * l * Q * N * P ^ 2) + 2 * (N * Q2 * P ^ 2) := by gcongr
        _ ≤ 2 * (262144 * l * (2 * Q2) * N * P ^ 2) + 2 * (N * Q2 * P ^ 2) := by gcongr
        _ = ((1048576 * l + 2) * N * Q2) * P ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right key (by positivity)
  have hB3 : (ell * (m + t)) ^ 2 * T ≤ 8400000 * l ^ 3 * N * Q2 := by
    have hl3 : l ≤ l ^ 3 := by
      calc l = l ^ 1 := by ring
        _ ≤ l ^ 3 := Nat.pow_le_pow_right hl1 (by norm_num)
    have hl31 : 1 ≤ l ^ 3 := Nat.one_le_pow _ _ hl1
    calc (ell * (m + t)) ^ 2 * T = (ell * m + ell * t) ^ 2 * T := by ring
      _ ≤ (2 * (ell * m) ^ 2 + 2 * (ell * t) ^ 2) * T := by
          gcongr
          exact sq_add_le _ _
      _ = 2 * ((ell * m) ^ 2 * T) + 2 * ((ell * t) ^ 2 * T) := by ring
      _ ≤ 2 * (1296 * l ^ 3 * N * Q2) + 2 * ((1048576 * l + 2) * N * Q2) := by gcongr
      _ ≤ 2 * (1296 * l ^ 3 * N * Q2) + 2 * ((1048576 * l ^ 3 + 2 * l ^ 3) * N * Q2) := by
          gcongr
          omega
      _ ≤ 8400000 * l ^ 3 * N * Q2 := by ring_nf; linarith [Nat.zero_le (l ^ 3 * N * Q2)]
  exact ⟨hm1, hell1, hmtP, hA4, R6b, hB1, hB2, hB3⟩

lemma nonrainbow_nat (N T P Q Q2 l M0 t : ℕ) (hN : 1 ≤ N) (hTN : T ≤ N)
    (hNP : N ≤ P) (hPQ : P ≤ Q) (hQQ2 : Q ≤ 2 * Q2)
    (hl1 : 1 ≤ l) (hM0 : M0 = P ^ 2 / (32 * Q)) (ht : t = Nat.sqrt (T * P / (Q * l)))
    (hR : ¬ (1 ≤ M0 ∧ 1 ≤ t ∧ t ≤ M0)) : N * T ≤ 2048 * Q2 * l := by
  have hQ1 : 1 ≤ Q := by omega
  have hQl : 1 ≤ Q * l := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have R2 : P ^ 2 < (M0 + 1) * (32 * Q) := by
    have := Nat.lt_div_mul_add (a := P ^ 2) (b := 32 * Q) (by omega)
    rw [← hM0] at this; linarith
  have R3 : t * t * (Q * l) ≤ T * P := by
    have h1 : t * t ≤ T * P / (Q * l) := by rw [ht]; exact Nat.sqrt_le _
    calc t * t * (Q * l) ≤ T * P / (Q * l) * (Q * l) := Nat.mul_le_mul_right _ h1
      _ ≤ T * P := Nat.div_mul_le_self _ _
  have hNT : N * T ≤ P ^ 2 := by
    calc N * T ≤ P * P := Nat.mul_le_mul hNP (le_trans hTN hNP)
      _ = P ^ 2 := by ring
  have hl2 : 2048 * Q2 ≤ 2048 * Q2 * l := Nat.le_mul_of_pos_right _ hl1
  rcases Nat.eq_zero_or_pos M0 with h0 | h0
  · rw [h0] at R2
    omega
  rcases Nat.eq_zero_or_pos t with h1 | h1
  · -- T P < Q l
    have hz : T * P / (Q * l) = 0 := by
      rw [ht] at h1
      exact Nat.sqrt_eq_zero.mp h1
    have h2 := Nat.lt_div_mul_add (a := T * P) (b := Q * l) (by omega)
    rw [hz] at h2
    simp only [zero_mul, zero_add] at h2
    have h3 : N * T ≤ T * P := by
      calc N * T = T * N := by ring
        _ ≤ T * P := Nat.mul_le_mul_left _ hNP
    have h4 : Q * l ≤ 2 * Q2 * l := Nat.mul_le_mul_right _ hQQ2
    have h5 : 2 * Q2 * l ≤ 2048 * Q2 * l := by gcongr; norm_num
    omega
  · have htM : M0 + 1 ≤ t := by omega
    have hP1 : 1 ≤ P := by omega
    have k1 : P ^ 2 ≤ t * (32 * Q) := by
      calc P ^ 2 ≤ (M0 + 1) * (32 * Q) := R2.le
        _ ≤ t * (32 * Q) := Nat.mul_le_mul_right _ htM
    have k2 : P ^ 4 * (Q * l) ≤ (1024 * Q ^ 2 * T) * P := by
      calc P ^ 4 * (Q * l) = (P ^ 2) ^ 2 * (Q * l) := by ring
        _ ≤ (t * (32 * Q)) ^ 2 * (Q * l) := by gcongr
        _ = 1024 * Q ^ 2 * (t * t * (Q * l)) := by ring
        _ ≤ 1024 * Q ^ 2 * (T * P) := by gcongr
        _ = (1024 * Q ^ 2 * T) * P := by ring
    have k3 : P ^ 3 * (Q * l) ≤ 1024 * Q ^ 2 * T := by
      have : P ^ 3 * (Q * l) * P ≤ (1024 * Q ^ 2 * T) * P := by
        calc P ^ 3 * (Q * l) * P = P ^ 4 * (Q * l) := by ring
          _ ≤ _ := k2
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have k4 : P ^ 3 * Q ≤ 1024 * Q ^ 2 * P := by
      calc P ^ 3 * Q = P ^ 3 * (Q * 1) := by ring
        _ ≤ P ^ 3 * (Q * l) := by gcongr
        _ ≤ 1024 * Q ^ 2 * T := k3
        _ ≤ 1024 * Q ^ 2 * P := by gcongr; omega
    have k5 : P ^ 2 ≤ 1024 * Q := by
      have : P ^ 2 * (P * Q) ≤ 1024 * Q * (P * Q) := by
        calc P ^ 2 * (P * Q) = P ^ 3 * Q := by ring
          _ ≤ 1024 * Q ^ 2 * P := k4
          _ = 1024 * Q * (P * Q) := by ring
      exact Nat.le_of_mul_le_mul_right this (by positivity)
    omega

lemma le_mul_sqrt (x c z : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2 * z) :
    x ≤ c * Real.sqrt z := by
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt h

lemma real_rainbow (D L l N T q2 x : ℝ) (hD : 1 ≤ D) (hL : 1 ≤ L) (hl0 : 0 ≤ l)
    (hlL : l ≤ 3 * D * L) (hT : 0 < T) (hN : 0 ≤ N) (hq : 0 ≤ q2) (hx : 0 ≤ x)
    (h : x ^ 2 * T ≤ 8400000 * l ^ 3 * N * q2) :
    x ≤ 20000 * D ^ 2 * (L ^ 2 * Real.sqrt (N * q2 / T)) := by
  have hl3 : l ^ 3 ≤ 27 * D ^ 3 * L ^ 4 :=
    calc l ^ 3 ≤ (3 * D * L) ^ 3 := pow_le_pow_left₀ hl0 hlL 3
      _ = 27 * D ^ 3 * L ^ 3 := by ring
      _ ≤ 27 * D ^ 3 * L ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num)) (by positivity)
  have hD34 : D ^ 3 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  rw [← mul_assoc]
  apply le_mul_sqrt _ _ _ hx (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ hT]
  have hX : 0 ≤ D ^ 4 * L ^ 4 * (N * q2) := by positivity
  calc x ^ 2 * T ≤ 8400000 * l ^ 3 * N * q2 := h
    _ ≤ 8400000 * (27 * D ^ 3 * L ^ 4) * N * q2 := by gcongr
    _ ≤ 8400000 * (27 * D ^ 4 * L ^ 4) * N * q2 := by gcongr
    _ = 226800000 * (D ^ 4 * L ^ 4 * (N * q2)) := by ring
    _ ≤ 400000000 * (D ^ 4 * L ^ 4 * (N * q2)) := by gcongr; norm_num
    _ = (20000 * D ^ 2 * L ^ 2) ^ 2 * (N * q2) := by ring

lemma real_nonrainbow (D L l N T q2 : ℝ) (hD : 1 ≤ D) (hL : 1 ≤ L) (hl0 : 0 ≤ l)
    (hlL : l ≤ 3 * D * L) (hT : 0 < T) (hN : 0 ≤ N) (hq : 0 ≤ q2)
    (h : N * T ≤ 2048 * q2 * l) :
    N ≤ 20000 * D ^ 2 * (L ^ 2 * Real.sqrt (N * q2 / T)) := by
  rw [← mul_assoc]
  apply le_mul_sqrt _ _ _ hN (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ hT]
  have hX : 0 ≤ D ^ 4 * L ^ 4 * (N * q2) := by positivity
  have hD4 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have hL4 : L ≤ L ^ 4 := le_self_pow₀ hL (by norm_num)
  calc N ^ 2 * T = N * (N * T) := by ring
    _ ≤ N * (2048 * q2 * l) := by gcongr
    _ ≤ N * (2048 * q2 * (3 * D * L)) := by gcongr
    _ = 6144 * (D * L * (N * q2)) := by ring
    _ ≤ 6144 * (D ^ 4 * L ^ 4 * (N * q2)) := by gcongr
    _ ≤ 400000000 * (D ^ 4 * L ^ 4 * (N * q2)) := by gcongr; norm_num
    _ = (20000 * D ^ 2 * L ^ 2) ^ 2 * (N * q2) := by ring

lemma prime_facts (N : ℕ) (hN : 1 ≤ N) :
    N ≤ RecoveryStorage3SUM.FN.primeAbove N ∧ (RecoveryStorage3SUM.FN.primeAbove N).Prime ∧
      RecoveryStorage3SUM.FN.primeAbove N ≤ 2 * N := by
  unfold RecoveryStorage3SUM.FN.primeAbove
  have hs := Nat.find_spec (Nat.exists_infinite_primes N)
  obtain ⟨p, hp, hNp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have hmin := Nat.find_min' (Nat.exists_infinite_primes N) ⟨hNp.le, hp⟩
  exact ⟨hs.1, hs.2, le_trans hmin hp2⟩

def q2 (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter fun x => f x.1 = f x.2).card

lemma N_le_q2 (N : ℕ) (f : ℕ → ℕ) : N ≤ q2 N f := by
  unfold q2
  have : (Finset.range N).image (fun u => (u, u)) ⊆
      ((Finset.range N ×ˢ Finset.range N).filter fun x => f x.1 = f x.2) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    simp [hu]
  calc N = ((Finset.range N).image (fun u => (u, u))).card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
        simp
    _ ≤ _ := Finset.card_le_card this

lemma coll_facts (N P : ℕ) (f : ℕ → ℕ) (hNP : N ≤ P) (hf : ∀ x < N, f x < N) :
    P ≤ RecoveryStorage3SUM.Rainbow.collCount P (RecoveryStorage3SUM.FN.gExt N f) ∧
    RecoveryStorage3SUM.Rainbow.collCount P (RecoveryStorage3SUM.FN.gExt N f) ≤ P ^ 2 ∧
    RecoveryStorage3SUM.Rainbow.collCount P (RecoveryStorage3SUM.FN.gExt N f) ≤
      q2 N f + (P - N) := by
  unfold RecoveryStorage3SUM.Rainbow.collCount
  refine ⟨?_, ?_, ?_⟩
  · have : (Finset.range P).image (fun u => (u, u)) ⊆
        ((Finset.range P ×ˢ Finset.range P).filter fun uv =>
          RecoveryStorage3SUM.FN.gExt N f uv.1 = RecoveryStorage3SUM.FN.gExt N f uv.2) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      simp [hu]
    calc P = ((Finset.range P).image (fun u => (u, u))).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
          simp
      _ ≤ _ := Finset.card_le_card this
  · calc _ ≤ (Finset.range P ×ˢ Finset.range P).card := Finset.card_filter_le _ _
      _ = P ^ 2 := by simp [Finset.card_product, sq]
  · have hsub : ((Finset.range P ×ˢ Finset.range P).filter fun uv =>
          RecoveryStorage3SUM.FN.gExt N f uv.1 = RecoveryStorage3SUM.FN.gExt N f uv.2) ⊆
        ((Finset.range N ×ˢ Finset.range N).filter fun x => f x.1 = f x.2) ∪
          (Finset.Ico N P).image (fun u => (u, u)) := by
      intro x h
      obtain ⟨u, v⟩ := x
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
      obtain ⟨⟨hu, hv⟩, hg⟩ := h
      simp only [RecoveryStorage3SUM.FN.gExt] at hg
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      by_cases hu' : u < N <;> by_cases hv' : v < N <;> simp only [hu', hv', if_true, if_false] at hg
      · left; exact ⟨⟨hu', hv'⟩, hg⟩
      · have := hf u hu'; omega
      · have := hf v hv'; omega
      · right; exact ⟨u, ⟨by omega, hu⟩, rfl, hg⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ q2 N f + (P - N) := by
        unfold q2
        gcongr
        calc _ ≤ (Finset.Ico N P).card := Finset.card_image_le
          _ = P - N := Nat.card_Ico N P

lemma cp_eq (N : ℕ) (f : ℕ → ℕ) :
    RecoveryStorage3SUM.Adaptive.collisionProb N f = (q2 N f : ℝ) / (N : ℝ) ^ 2 := by
  unfold RecoveryStorage3SUM.Adaptive.collisionProb q2
  congr 3

lemma log_ge_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log ((N : ℝ) + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma lam_le (D N : ℕ) (hN : 1 ≤ N) :
    (RecoveryStorage3SUM.FN.lam D N : ℝ) ≤ 3 * D * Real.log ((N : ℝ) + 2) := by
  unfold RecoveryStorage3SUM.FN.lam
  set k := Nat.log 2 (N + 2) with hk
  have h1 : 2 ^ k ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : (k : ℝ) * Real.log 2 ≤ Real.log ((N : ℝ) + 2) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h1
  have h3 := Real.log_two_gt_d9
  have hL := log_ge_one N hN
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 : (k : ℝ) * 0.6931471803 ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h3.le hk0
  have hk2 : (k : ℝ) + 1 ≤ 3 * Real.log ((N : ℝ) + 2) := by linarith
  push_cast
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  calc (D : ℝ) * ((k : ℝ) + 1) ≤ D * (3 * Real.log ((N : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hk2 hD
    _ = 3 * D * Real.log ((N : ℝ) + 2) := by ring

end RS3_W5

open RecoveryStorage3SUM.FN RecoveryStorage3SUM.Adaptive in
theorem solution (D : ℕ) (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
      let pr := params N T D f
      let S0 : ℝ := Real.log ((N : ℝ) + 2) ^ 2 *
        Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))
      N ≤ pr.P ∧ pr.P ≤ 2 * N ∧ pr.P.Prime ∧ pr.P ≤ pr.Q ∧ pr.Q ≤ pr.P ^ 2 ∧
      (rainbowRegime pr →
        1 ≤ pr.m ∧ 1 ≤ pr.t ∧ 1 ≤ pr.ell ∧ pr.m * pr.t ≤ pr.P ∧
        32 * (pr.m * pr.t) * pr.Q ≤ pr.P ^ 2 ∧ 8 * pr.P * pr.l ≤ pr.ell * (pr.m * pr.t) ∧
        ((pr.ell * (pr.m + pr.t) : ℕ) : ℝ) ≤ K * S0 ∧ ((pr.ell * pr.t * pr.t : ℕ) : ℝ) ≤ K * T ∧
        ((pr.ell * pr.m * pr.t : ℕ) : ℝ) ≤ K * Real.log ((N : ℝ) + 2) * N) ∧
      (¬ rainbowRegime pr → (N : ℝ) ≤ K * S0) := by
  refine ⟨20000 * (D : ℝ) ^ 2, by positivity, ?_⟩
  intro N T f hN hT hTN hf pr S0
  obtain ⟨hNP, hPprime, hP2⟩ := RS3_W5.prime_facts N hN
  have hPd : pr.P = primeAbove N := rfl
  rw [← hPd] at hNP hPprime hP2
  obtain ⟨hPQ, hQP2, hQq⟩ := RS3_W5.coll_facts N pr.P f hNP hf
  have hQd : pr.Q = RecoveryStorage3SUM.Rainbow.collCount pr.P (gExt N f) := rfl
  rw [← hQd] at hPQ hQP2 hQq
  have hNq := RS3_W5.N_le_q2 N f
  have hQQ2 : pr.Q ≤ 2 * RS3_W5.q2 N f := by omega
  have hl1 : 1 ≤ pr.l := by
    show 1 ≤ lam D N
    unfold lam
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlL : (pr.l : ℝ) ≤ 3 * D * Real.log ((N : ℝ) + 2) := RS3_W5.lam_le D N hN
  have hL := RS3_W5.log_ge_one N hN
  have hM0 : pr.M0 = pr.P ^ 2 / (32 * pr.Q) := rfl
  have ht : pr.t = Nat.sqrt (T * pr.P / (pr.Q * pr.l)) := rfl
  have hm : pr.m = pr.M0 / pr.t := rfl
  have hell : pr.ell = (8 * pr.P * pr.l + pr.m * pr.t - 1) / (pr.m * pr.t) := rfl
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hS0 : S0 = Real.log ((N : ℝ) + 2) ^ 2 * Real.sqrt ((N : ℝ) * (RS3_W5.q2 N f : ℝ) / T) := by
    show Real.log ((N : ℝ) + 2) ^ 2 * Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) = _
    rw [RS3_W5.cp_eq]
    have hN0 : (N : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                                 linarith
    congr 2
    field_simp
  refine ⟨hNP, hP2, hPprime, hPQ, hQP2, ?_, ?_⟩
  · intro hR
    obtain ⟨hR1, hR2, hR3⟩ := hR
    obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3⟩ := RS3_W5.rainbow_nat N T pr.P pr.Q (RS3_W5.q2 N f)
      pr.l pr.M0 pr.t pr.m pr.ell hN hT hTN hNP hP2 hPQ hQQ2 hNq hl1 hM0 ht hm hell hR1 hR2 hR3
    refine ⟨a1, hR2, a2, a3, a4, a5, ?_, ?_, ?_⟩
    · rw [hS0]
      apply RS3_W5.real_rainbow (D : ℝ) _ (pr.l : ℝ) _ _ _ _ hD1 hL (Nat.cast_nonneg _) hlL hTpos
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact_mod_cast b3
    · have h1 : ((pr.ell * pr.t * pr.t : ℕ) : ℝ) ≤ 1025 * T := by exact_mod_cast b1
      have h2 : (1025 : ℝ) ≤ 20000 * (D : ℝ) ^ 2 := by nlinarith
      nlinarith
    · have h1 : ((pr.ell * pr.m * pr.t : ℕ) : ℝ) ≤ 16 * N * pr.l + 2 * N := by exact_mod_cast b2
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hLN : (0 : ℝ) ≤ Real.log ((N : ℝ) + 2) * N := by positivity
      have h2 : (16 * N * pr.l + 2 * N : ℝ) ≤ 50 * D * (Real.log ((N : ℝ) + 2) * N) := by
        have := mul_le_mul_of_nonneg_left hlL hN0
        nlinarith
      have h3 : 50 * (D : ℝ) * (Real.log ((N : ℝ) + 2) * N) ≤
          20000 * (D : ℝ) ^ 2 * (Real.log ((N : ℝ) + 2) * N) := by
        apply mul_le_mul_of_nonneg_right _ hLN
        nlinarith
      calc ((pr.ell * pr.m * pr.t : ℕ) : ℝ) ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ _ := h3
        _ = 20000 * (D : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) * N := by ring
  · intro hR
    have hn := RS3_W5.nonrainbow_nat N T pr.P pr.Q (RS3_W5.q2 N f) pr.l pr.M0 pr.t hN hTN hNP hPQ
      hQQ2 hl1 hM0 ht hR
    rw [hS0]
    apply RS3_W5.real_nonrainbow (D : ℝ) _ (pr.l : ℝ) _ _ _ hD1 hL (Nat.cast_nonneg _) hlL hTpos
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast hn
