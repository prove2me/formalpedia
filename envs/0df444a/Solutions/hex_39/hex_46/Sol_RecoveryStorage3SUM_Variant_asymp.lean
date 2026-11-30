-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.asymp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:41.731399+00:00
-- url     : https://prove2.me/submissions/64fed540-cc52-487c-8b6b-afbb53ea3721

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
import Theorems.hex_e7.hex_3f.Thm_RecoveryStorage3SUM_Variant_asymp_roots

set_option autoImplicit false

open RecoveryStorage3SUM.Variant

namespace RS3_F4

lemma lg_facts (n : ℕ) : Real.log ((n : ℝ) + 2) ≤ (lg n : ℝ) ∧ ((n : ℝ) + 2) ≤ 2 ^ lg n ∧
    (lg n : ℝ) ≤ n + 2 ∧ 0 < Real.log ((n : ℝ) + 2) := by
  have h1 : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _
  have h1R : (n : ℝ) + 2 ≤ 2 ^ lg n := by exact_mod_cast h1.le
  have hpos : (0 : ℝ) < n + 2 := by positivity
  refine ⟨?_, h1R, ?_, Real.log_pos (by linarith)⟩
  · have h3 := Real.log_le_log hpos h1R
    rw [Real.log_pow] at h3
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
    have : (0 : ℝ) ≤ lg n := by positivity
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  · have : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
    have : lg n ≤ n + 2 := by unfold lg; omega
    exact_mod_cast this

lemma lg_big (n M : ℕ) (h : 2 ^ M ≤ n) : M ≤ lg n := by
  have : M ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  unfold lg; omega


lemma t1 (dd : ℕ) (N W g ℓ r1 S : ℝ) (hW : N + 2 = W) (hN1 : 1 ≤ N) (hW130 : 130 ≤ W)
    (hℓG : ℓ ≤ g) (hℓ0 : 0 < ℓ) (hℓ : Real.exp ℓ = W) (h34 : (dd : ℝ) + 3 ≤ 3 / 4 * g)
    (hSt : 3 / 4 * N * g ^ 2 ≤ r1 * g ^ 2 * S) :
    N ^ 2 * Real.exp (-(r1 * g ^ 2 * S / N)) ≤ 1 / W ^ dd / 4 := by
  have hW0 : 0 < W := by linarith
  have hWdd : 0 < W ^ dd := by positivity
  have e1 : Real.exp (-(r1 * g ^ 2 * S / N)) ≤ Real.exp (-(((dd + 3 : ℕ) : ℝ) * ℓ)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [le_div_iff₀ (by linarith)]
    push_cast
    have hg0 : 0 ≤ g := by linarith
    have : ((dd : ℝ) + 3) * ℓ ≤ 3 / 4 * g * g := by
      calc ((dd : ℝ) + 3) * ℓ ≤ (3 / 4 * g) * g := by gcongr
        _ = 3 / 4 * g * g := by ring
    nlinarith
  have e2 : Real.exp (-(((dd + 3 : ℕ) : ℝ) * ℓ)) = 1 / W ^ (dd + 3) := by
    rw [Real.exp_neg, Real.exp_nat_mul, hℓ, one_div]
  calc N ^ 2 * Real.exp (-(r1 * g ^ 2 * S / N)) ≤ N ^ 2 * (1 / W ^ (dd + 3)) := by
        rw [← e2]; gcongr
    _ ≤ 1 / W ^ dd / 4 := by
        rw [pow_add, div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hNW2 : N ^ 2 ≤ W ^ 2 := by gcongr; linarith
        have hW32 : 4 * W ^ 2 ≤ W ^ 3 := by
          have : 0 ≤ W ^ 2 := by positivity
          nlinarith
        have : 4 * N ^ 2 ≤ W ^ 3 := by linarith
        have := mul_le_mul_of_nonneg_left this hWdd.le
        nlinarith

lemma t2 (dd G : ℕ) (W g : ℝ) (hW130 : 130 ≤ W) (hgW : g ≤ W) (hW2 : W ≤ 2 ^ G) :
    g * (1 / 2 : ℝ) ^ ((dd + 2) * G) ≤ 1 / W ^ dd / 4 := by
  have hW0 : 0 < W := by linarith
  have hWdd : 0 < W ^ dd := by positivity
  rw [one_div_pow, pow_mul', ← mul_div_assoc, mul_one]
  calc g / ((2 : ℝ) ^ G) ^ (dd + 2) ≤ W / W ^ (dd + 2) :=
        div_le_div₀ hW0.le hgW (by positivity) (pow_le_pow_left₀ hW0.le hW2 _)
    _ ≤ 1 / W ^ dd / 4 := by
        rw [pow_add, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ W ^ dd * W := by positivity
        nlinarith

lemma p1 (C11 S N ℓ r2 r3 g : ℝ) (hC11 : 0 < C11) (hS0 : 0 ≤ S) (hS3 : S ≤ 3 * r2)
    (hN1 : 1 ≤ N) (h23 : N * r2 ≤ 2 * r3) (hr3 : 0 < r3) (hg1 : 1 ≤ g) (hℓ0 : 0 < ℓ)
    (hℓG : ℓ ≤ g) : C11 * S * N * ℓ / (r3 * g ^ 3) ≤ 6 * C11 / g ^ 2 := by
  have hg0 : 0 < g := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hSN : S * N ≤ 6 * r3 := by nlinarith
  calc C11 * S * N * ℓ * g ^ 2 = C11 * (S * N) * (ℓ * g ^ 2) := by ring
    _ ≤ C11 * (6 * r3) * (g * g ^ 2) := by gcongr
    _ = 6 * C11 * (r3 * g ^ 3) := by ring

lemma p2 (C11 N ℓ r1 r3 g : ℝ) (hC11 : 0 < C11) (h13 : N ^ 2 ≤ 4 * r1 * r3) (hr1 : 0 < r1)
    (hr3 : 0 < r3) (hg1 : 1 ≤ g) (hℓ0 : 0 < ℓ) (hℓG : ℓ ≤ g) :
    C11 * N ^ 2 * ℓ / ((r3 * g ^ 3) * (r1 * g ^ 2)) ≤ 4 * C11 / g ^ 2 := by
  have hg0 : 0 < g := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hg35 : g ^ 3 ≤ g ^ 5 := pow_le_pow_right₀ hg1 (by norm_num)
  calc C11 * N ^ 2 * ℓ * g ^ 2 = C11 * N ^ 2 * (ℓ * g ^ 2) := by ring
    _ ≤ C11 * (4 * r1 * r3) * (g * g ^ 2) := by gcongr
    _ = C11 * (4 * r1 * r3) * g ^ 3 := by ring
    _ ≤ C11 * (4 * r1 * r3) * g ^ 5 := by gcongr
    _ = 4 * C11 * ((r3 * g ^ 3) * (r1 * g ^ 2)) := by ring

lemma p3 (G : ℕ) (W r1 g : ℝ) (hW0 : 0 < W) (hW2 : W ≤ 2 ^ G) (hr1 : 0 < r1) (hr1W : r1 ≤ W)
    (hg0 : 0 < g) (hgW : g ≤ W) :
    2 * (r1 * g ^ 2) * ((2 * (r1 * g ^ 2)) / (6 * (r1 * g ^ 2))) ^ (5 * G) ≤ 2 / g ^ 2 := by
  have h13' : (2 * (r1 * g ^ 2)) / (6 * (r1 * g ^ 2)) = 1 / 3 := by
    field_simp; ring
  rw [h13', one_div_pow]
  have h3p : W ^ 5 ≤ (3 : ℝ) ^ (5 * G) := by
    rw [pow_mul']
    calc W ^ 5 ≤ ((2 : ℝ) ^ G) ^ 5 := pow_le_pow_left₀ hW0.le hW2 _
      _ ≤ ((3 : ℝ) ^ G) ^ 5 := by gcongr; norm_num
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hg4 : g ^ 4 ≤ W ^ 4 := by gcongr
  calc 2 * (r1 * g ^ 2) * g ^ 2 = 2 * (r1 * g ^ 4) := by ring
    _ ≤ 2 * (W * W ^ 4) := by gcongr
    _ = 2 * W ^ 5 := by ring
    _ ≤ 2 * (3 : ℝ) ^ (5 * G) := by gcongr

lemma t3 (H κ dd E G : ℕ) (hE : E = κ + dd + 3) (W q Q g : ℝ) (hQ0 : 0 < Q)
    (hW130 : 130 ≤ W) (hW2 : W ≤ 2 ^ G) (hWH : 4 * (2 * (H : ℝ) + 1) ≤ W)
    (hq0 : 0 ≤ q) (hq : q ≤ Q / g ^ 2) (hg1 : 1 ≤ g) (hgQ : 2 * Q * 2 ^ E ≤ g) :
    (2 * (H : ℝ) * W ^ κ + 1) * (2 * q) ^ G ≤ 1 / W ^ dd / 4 := by
  have hW0 : 0 < W := by linarith
  have hg0 : 0 < g := by linarith
  have hWdd : 0 < W ^ dd := by positivity
  have hH0 : (0 : ℝ) ≤ H := by positivity
  have hqle : 2 * q ≤ 1 / 2 ^ E := by
    have h2 : 2 * Q * 2 ^ E ≤ g ^ 2 := by nlinarith
    calc 2 * q ≤ 2 * (Q / g ^ 2) := by gcongr
      _ ≤ 1 / 2 ^ E := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hpow : (2 * q) ^ G ≤ 1 / W ^ E := by
    calc (2 * q) ^ G ≤ (1 / 2 ^ E) ^ G := by gcongr
      _ = 1 / ((2 : ℝ) ^ G) ^ E := by rw [one_div_pow, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ 1 / W ^ E := by gcongr
  have hWk : 1 ≤ W ^ κ := one_le_pow₀ (by linarith)
  calc (2 * (H : ℝ) * W ^ κ + 1) * (2 * q) ^ G ≤ ((2 * H + 1) * W ^ κ) * (1 / W ^ E) := by
        gcongr; nlinarith
    _ ≤ 1 / W ^ dd / 4 := by
        rw [hE, pow_add, pow_add, mul_one_div, div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hW3 : W ≤ W ^ 3 := by
          have : 1 ≤ W ^ 2 := one_le_pow₀ (by linarith)
          nlinarith
        have hWk0 : 0 ≤ W ^ κ * W ^ dd := by positivity
        have := mul_le_mul_of_nonneg_left (hWH.trans hW3) hWk0
        nlinarith

lemma t4 (dd : ℕ) (W r1 r3 g : ℝ) (hW130 : 130 ≤ W) (hr1 : 0 < r1) (hr1W : r1 ≤ W)
    (hr3 : 0 < r3) (hg1 : 1 ≤ g) (hgW : g ≤ W) (hbase : W ≤ 2 * r3 + 2) :
    g * (5 * g) * (6 * (r1 * g ^ 2)) * (2 * (r3 * g ^ 3) + 2) ^ (-(((dd + 7 : ℕ) : ℝ) - 1))
      ≤ 1 / W ^ dd / 4 := by
  have hW0 : 0 < W := by linarith
  have hg0 : 0 < g := by linarith
  have hWdd : 0 < W ^ dd := by positivity
  have hex : (-(((dd + 7 : ℕ) : ℝ) - 1)) = -((dd + 6 : ℕ) : ℝ) := by push_cast; ring
  have hbase' : W ≤ 2 * (r3 * g ^ 3) + 2 := by
    have : r3 ≤ r3 * g ^ 3 := le_mul_of_one_le_right hr3.le (one_le_pow₀ hg1)
    linarith
  rw [hex, Real.rpow_neg (by positivity), Real.rpow_natCast, ← one_div]
  have hJKL : g * (5 * g) * (6 * (r1 * g ^ 2)) ≤ 30 * W ^ 5 := by
    have hg4 : g ^ 4 ≤ W ^ 4 := by gcongr
    calc g * (5 * g) * (6 * (r1 * g ^ 2)) = 30 * (r1 * g ^ 4) := by ring
      _ ≤ 30 * (W * W ^ 4) := by gcongr
      _ = 30 * W ^ 5 := by ring
  calc g * (5 * g) * (6 * (r1 * g ^ 2)) * (1 / (2 * (r3 * g ^ 3) + 2) ^ (dd + 6))
      ≤ 30 * W ^ 5 * (1 / W ^ (dd + 6)) := by gcongr
    _ ≤ 1 / W ^ dd / 4 := by
        rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have e : W ^ (dd + 6) = W ^ dd * W * W ^ 5 := by ring
        rw [e]
        have hWdd5 : 0 ≤ W ^ dd * W ^ 5 := by positivity
        have := mul_le_mul_of_nonneg_left hW130 hWdd5
        nlinarith

lemma sum_core (H κ dd E G : ℕ) (hE : E = κ + dd + 3) (C11 Q d N ℓ r1 r2 r3 S Mr : ℝ)
    (hC11 : 0 < C11) (hQ : Q = 10 * C11 + 2) (hddR : d ≤ dd)
    (hMge : 2 * Q * 2 ^ E + 4 * dd + 8 * H + 130 ≤ Mr) (hgM : Mr ≤ (G : ℝ)) (hMN : Mr ≤ N)
    (hℓG : ℓ ≤ G) (hW2 : N + 2 ≤ 2 ^ G) (hGW : (G : ℝ) ≤ N + 2) (hℓ0 : 0 < ℓ)
    (hℓ : Real.exp ℓ = N + 2)
    (hr1 : 1 ≤ r1) (hr1n : r1 ≤ N) (h23 : N * r2 ≤ 2 * r3)
    (h3 : N ≤ 2 * r3) (h13 : N ^ 2 ≤ 4 * r1 * r3)
    (hS0 : 0 ≤ S) (hS3 : S ≤ 3 * r2) (hSt : 3 / 4 * N * (G : ℝ) ^ 2 ≤ r1 * (G : ℝ) ^ 2 * S) :
    N ^ 2 * Real.exp (-(r1 * (G : ℝ) ^ 2 * S / N)) + (G : ℝ) * (1 / 2 : ℝ) ^ ((dd + 2) * G) +
      (2 * (H : ℝ) * (N + 2) ^ κ + 1) *
        (2 * (C11 * S * N * ℓ / (r3 * (G : ℝ) ^ 3) +
          C11 * N ^ 2 * ℓ / ((r3 * (G : ℝ) ^ 3) * (r1 * (G : ℝ) ^ 2)) +
          2 * (r1 * (G : ℝ) ^ 2) * ((2 * (r1 * (G : ℝ) ^ 2)) / (6 * (r1 * (G : ℝ) ^ 2))) ^ (5 * G)))
          ^ G +
      (G : ℝ) * (5 * (G : ℝ)) * (6 * (r1 * (G : ℝ) ^ 2)) *
        (2 * (r3 * (G : ℝ) ^ 3) + 2) ^ (-(((dd + 7 : ℕ) : ℝ) - 1)) ≤ (N + 2) ^ (-d) := by
  generalize hg : (G : ℝ) = g at *
  generalize hW : N + 2 = W at *
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hQ0 : 0 < Q := by rw [hQ]; linarith
  have hE0 : (0 : ℝ) < 2 * Q * 2 ^ E := by positivity
  have hdd0 : (0 : ℝ) ≤ dd := by positivity
  have hH0 : (0 : ℝ) ≤ H := by positivity
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 < g := by linarith
  have hW130 : 130 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hr3pos : 0 < r3 := by linarith
  have hr1pos : 0 < r1 := by linarith
  have T1 := t1 dd N W g ℓ r1 S hW hN1 hW130 hℓG hℓ0 hℓ (by linarith) hSt
  have T2 := t2 dd G W g hW130 hGW hW2
  have P1 := p1 C11 S N ℓ r2 r3 g hC11 hS0 hS3 hN1 h23 hr3pos hg1 hℓ0 hℓG
  have P2 := p2 C11 N ℓ r1 r3 g hC11 h13 hr1pos hr3pos hg1 hℓ0 hℓG
  have P3 := p3 G W r1 g hW0 hW2 hr1pos (by linarith) hg0 hGW
  have hq0 : 0 ≤ C11 * S * N * ℓ / (r3 * g ^ 3) + C11 * N ^ 2 * ℓ / ((r3 * g ^ 3) * (r1 * g ^ 2)) +
      2 * (r1 * g ^ 2) * ((2 * (r1 * g ^ 2)) / (6 * (r1 * g ^ 2))) ^ (5 * G) := by positivity
  have hq : C11 * S * N * ℓ / (r3 * g ^ 3) + C11 * N ^ 2 * ℓ / ((r3 * g ^ 3) * (r1 * g ^ 2)) +
      2 * (r1 * g ^ 2) * ((2 * (r1 * g ^ 2)) / (6 * (r1 * g ^ 2))) ^ (5 * G) ≤ Q / g ^ 2 := by
    rw [hQ]
    calc _ ≤ 6 * C11 / g ^ 2 + 4 * C11 / g ^ 2 + 2 / g ^ 2 := by gcongr
      _ = (10 * C11 + 2) / g ^ 2 := by ring
  have T3 := t3 H κ dd E G hE W _ Q g hQ0 hW130 hW2 (by linarith) hq0 hq hg1 (by linarith)
  have T4 := t4 dd W r1 r3 g hW130 hr1pos (by linarith) hr3pos hg1 hGW (by linarith)
  have hfin : 1 / W ^ dd ≤ W ^ (-d) := by
    rw [Real.rpow_neg hW0.le, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hddR
  linarith [T1, T2, T3, T4]

theorem asymp_sum (a c : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (H κ : ℕ) (d : ℝ)
    (C11 : ℝ) (hC11 : 0 < C11) :
    ∃ n1 : ℕ, ∀ cfg : Cfg, cfg.a = a → cfg.c = c → cfg.cK = 5 → cfg.cJ = 1 →
      cfg.cA = ⌈d⌉₊ + 2 → cfg.D = ⌈d⌉₊ + 7 → ∀ n : ℕ, n1 ≤ n →
      (n : ℝ) ^ 2 * Real.exp (-((cfg.tau n : ℝ) * (cfg.s n : ℝ) / (n : ℝ))) +
          (cfg.J n : ℝ) * (1 / 2 : ℝ) ^ cfg.NA n +
          (2 * H * ((n : ℝ) + 2) ^ κ + 1) *
            (2 * (C11 * (cfg.s n : ℝ) * (n : ℝ) * Real.log ((n : ℝ) + 2) / (cfg.Rp n : ℝ) +
              C11 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((cfg.Rp n : ℝ) * (cfg.tau n : ℝ)) +
              2 * (cfg.tau n : ℝ) * ((2 * cfg.tau n : ℝ) / (cfg.L n : ℝ)) ^ cfg.K n)) ^ cfg.J n +
          (cfg.J n : ℝ) * (cfg.K n : ℝ) * (cfg.L n : ℝ) *
            (2 * (cfg.Rp n : ℝ) + 2) ^ (-(((⌈d⌉₊ + 7 : ℕ) : ℝ) - 1)) ≤
        ((n : ℝ) + 2) ^ (-d) := by
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ, dd = ⌈d⌉₊ := ⟨_, rfl⟩
  have hddR : d ≤ (dd : ℝ) := by rw [hdd]; exact Nat.le_ceil d
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = κ + dd + 3 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 10 * C11 + 2 := ⟨_, rfl⟩
  obtain ⟨M, hMge⟩ : ∃ M : ℕ, (2 * Q * 2 ^ E : ℝ) + 4 * dd + 8 * H + 130 ≤ M :=
    ⟨⌈2 * Q * 2 ^ E⌉₊ + 4 * dd + 8 * H + 130, by
      push_cast; have := Nat.le_ceil (2 * Q * 2 ^ E); linarith⟩
  refine ⟨2 ^ M, ?_⟩
  intro cfg ha hc' hK hJ hA hD n hn
  rw [← hdd]
  rw [← hdd] at hA
  have hMn : M ≤ n := le_trans Nat.lt_two_pow_self.le hn
  have hn1 : 1 ≤ n := by
    have : (130 : ℝ) ≤ M := by
      have : (0 : ℝ) ≤ 2 * Q * 2 ^ E + 4 * dd + 8 * H := by rw [hQ]; positivity
      linarith
    have : 130 ≤ M := by exact_mod_cast this
    omega
  have hGM : M ≤ lg n := lg_big n M hn
  clear hn
  obtain ⟨hr1, hr1n, h12, h23, h3, h13, -⟩ := asymp_roots a c n hc hac hn1
  obtain ⟨hℓG, hW2, hGW, hℓ0⟩ := lg_facts n
  have hR1nat : 1 ≤ rootP n (c - 2 * a) (2 * c) := by exact_mod_cast hr1
  have htau : (cfg.tau n : ℝ) = (rootP n (c - 2 * a) (2 * c) : ℝ) * (lg n : ℝ) ^ 2 := by
    simp only [Cfg.tau, ha, hc', max_eq_right hR1nat]; push_cast; ring
  have hL : (cfg.L n : ℝ) = 6 * ((rootP n (c - 2 * a) (2 * c) : ℝ) * (lg n : ℝ) ^ 2) := by
    rw [← htau]; simp only [Cfg.L]; push_cast; ring
  have hRp : (cfg.Rp n : ℝ) = (rootP n (3 * c + 2 * a) (2 * c) : ℝ) * (lg n : ℝ) ^ 3 := by
    simp only [Cfg.Rp, ha, hc']; push_cast; ring
  have hKe : cfg.K n = 5 * lg n := by simp only [Cfg.K, hK]
  have hJe : cfg.J n = lg n := by simp only [Cfg.J, hJ, one_mul]
  have hNA : cfg.NA n = (dd + 2) * lg n := by simp only [Cfg.NA, hA]
  have hsle : cfg.s n ≤ 3 * rootP n (c + 2 * a) (2 * c) := by
    simp only [Cfg.s, ha, hc']; exact min_le_left _ _
  have hSt : 3 / 4 * (n : ℝ) * (lg n : ℝ) ^ 2 ≤
      (rootP n (c - 2 * a) (2 * c) : ℝ) * (lg n : ℝ) ^ 2 * (cfg.s n : ℝ) := by
    simp only [Cfg.s, ha, hc']
    rcases min_cases (3 * rootP n (c + 2 * a) (2 * c)) n with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; push_cast; nlinarith [sq_nonneg (lg n : ℝ)]
    · rw [h]
      have := mul_le_mul_of_nonneg_right hr1 (by positivity : (0:ℝ) ≤ (lg n : ℝ) ^ 2 * n)
      nlinarith [sq_nonneg (lg n : ℝ)]
  rw [htau, hL, hRp, hNA]
  have hKR : (cfg.K n : ℝ) = 5 * (lg n : ℝ) := by rw [hKe]; push_cast; ring
  have hJR : (cfg.J n : ℝ) = (lg n : ℝ) := by rw [hJe]
  rw [hKR, hJR, hKe, hJe]
  have hS3 : (cfg.s n : ℝ) ≤ 3 * (rootP n (c + 2 * a) (2 * c) : ℝ) := by exact_mod_cast hsle
  exact sum_core H κ dd E (lg n) hE C11 Q d n _ _ _ _ _ M hC11 hQ hddR hMge
    (by exact_mod_cast hGM) (by exact_mod_cast hMn) hℓG hW2 hGW hℓ0
    (Real.exp_log (by positivity)) hr1 hr1n h23 h3 h13 (by positivity) hS3 hSt

lemma hsize_core (n L q R1 R3 G : ℕ) (hL : L = 6 * (R1 * G ^ 2)) (hqL : q * L ≤ n + L)
    (hG : 2 ≤ G) (hR1 : 1 ≤ R1) (hR3 : 1 ≤ R3) (h3 : (n : ℝ) ≤ 2 * R3)
    (h13 : (n : ℝ) ^ 2 ≤ 4 * R1 * R3) : n * q ≤ 2 * (R3 * G ^ 3) := by
  have hqLR : (q : ℝ) * (L : ℝ) ≤ n + L := by exact_mod_cast hqL
  have hLR : (L : ℝ) = 6 * ((R1 : ℝ) * (G : ℝ) ^ 2) := by rw [hL]; push_cast; ring
  have hg2 : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have hr1 : (1 : ℝ) ≤ R1 := by exact_mod_cast hR1
  have hr3 : (1 : ℝ) ≤ R3 := by exact_mod_cast hR3
  have hLRpos : (0 : ℝ) < L := by rw [hLR]; positivity
  have key : (n : ℝ) * q * L ≤ 2 * ((R3 : ℝ) * (G : ℝ) ^ 3) * L := by
    have h1 : (n : ℝ) * q * L ≤ (n : ℝ) * (n + L) := by
      rw [mul_assoc]; gcongr
    rw [hLR] at h1 ⊢
    have hG2 : (4 : ℝ) ≤ (G : ℝ) ^ 2 := by nlinarith
    have hg5 : (G : ℝ) ^ 2 * 8 ≤ (G : ℝ) ^ 5 := by
      have : (8 : ℝ) ≤ (G : ℝ) ^ 3 := by nlinarith
      have e : (G : ℝ) ^ 5 = (G : ℝ) ^ 2 * (G : ℝ) ^ 3 := by ring
      rw [e]; gcongr
    have hP : 0 < (R1 : ℝ) * R3 := by positivity
    have hnL : (n : ℝ) * (6 * ((R1 : ℝ) * (G : ℝ) ^ 2)) ≤
        12 * ((R1 : ℝ) * R3) * (G : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 6 * (R1 : ℝ) * (G : ℝ) ^ 2)
      nlinarith
    have e : 2 * ((R3 : ℝ) * (G : ℝ) ^ 3) * (6 * ((R1 : ℝ) * (G : ℝ) ^ 2)) =
        12 * ((R1 : ℝ) * R3) * (G : ℝ) ^ 5 := by ring
    rw [e]
    have h5 := mul_le_mul_of_nonneg_left hg5 (by positivity : (0 : ℝ) ≤ 12 * ((R1 : ℝ) * R3))
    have h6 := mul_le_mul_of_nonneg_left hG2 (by positivity : (0 : ℝ) ≤ ((R1 : ℝ) * R3))
    nlinarith
  have : (n : ℝ) * q ≤ 2 * ((R3 : ℝ) * (G : ℝ) ^ 3) := le_of_mul_le_mul_right key hLRpos
  exact_mod_cast this

lemma l43_core (C3 N ℓ r1 r3 g : ℝ) (hC3 : 0 < C3) (hN : 1 ≤ N) (hℓ0 : 0 < ℓ) (hℓG : ℓ ≤ g)
    (hr1 : 0 < r1) (hr3 : 0 < r3) (h3 : N ≤ 2 * r3) (h13 : N ^ 2 ≤ 4 * r1 * r3)
    (hC3G : 4 * C3 ≤ g ^ 2) (hg1 : 1 ≤ g) :
    N ^ 2 + r1 * g ^ 2 * N ^ 2 / (6 * (r1 * g ^ 2)) + C3 * N ^ 3 * ℓ / (r3 * g ^ 3) +
      C3 * N ^ 4 * ℓ / (6 * (r1 * g ^ 2) * (r3 * g ^ 3)) ≤ 2 * N ^ 2 := by
  have hg0 : 0 < g := by linarith
  have hN2 : (0 : ℝ) ≤ N ^ 2 := by positivity
  have e1 : r1 * g ^ 2 * N ^ 2 / (6 * (r1 * g ^ 2)) = N ^ 2 / 6 := by field_simp
  have b1 : C3 * N ^ 3 * ℓ / (r3 * g ^ 3) ≤ N ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnl : N * ℓ ≤ 2 * r3 * g := by
      have := mul_le_mul h3 hℓG hℓ0.le (by positivity); linarith
    calc C3 * N ^ 3 * ℓ * 2 = 2 * C3 * N ^ 2 * (N * ℓ) := by ring
      _ ≤ 2 * C3 * N ^ 2 * (2 * r3 * g) := by gcongr
      _ = (4 * C3) * (N ^ 2 * r3 * g) := by ring
      _ ≤ g ^ 2 * (N ^ 2 * r3 * g) := by gcongr
      _ = N ^ 2 * (r3 * g ^ 3) := by ring
  have b2 : C3 * N ^ 4 * ℓ / (6 * (r1 * g ^ 2) * (r3 * g ^ 3)) ≤ N ^ 2 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hg35 : g ^ 3 ≤ g ^ 5 := pow_le_pow_right₀ hg1 (by norm_num)
    have hP : 0 ≤ r1 * r3 := by positivity
    calc C3 * N ^ 4 * ℓ * 6 = 6 * N ^ 2 * (C3 * (N ^ 2 * ℓ)) := by ring
      _ ≤ 6 * N ^ 2 * (C3 * ((4 * r1 * r3) * g)) := by gcongr
      _ = 6 * N ^ 2 * ((4 * C3) * (r1 * r3 * g)) := by ring
      _ ≤ 6 * N ^ 2 * (g ^ 2 * (r1 * r3 * g)) := by gcongr
      _ = 6 * N ^ 2 * ((r1 * r3) * g ^ 3) := by ring
      _ ≤ 6 * N ^ 2 * ((r1 * r3) * g ^ 5) := by gcongr
      _ = N ^ 2 * (6 * (r1 * g ^ 2) * (r3 * g ^ 3)) := by ring
  rw [e1]
  linarith

lemma rest (a c : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (C3 : ℝ) (hC3 : 0 < C3) :
    ∃ n1 : ℕ, ∀ cfg : Cfg, cfg.a = a → cfg.c = c → cfg.cK = 5 → ∀ n : ℕ, n1 ≤ n →
      1 ≤ n ∧ 1 ≤ cfg.tau n ∧ 1 ≤ cfg.L n ∧ 4 * cfg.tau n ≤ cfg.L n ∧ 2 ≤ cfg.Rp n ∧
      (cfg.Rp n : ℝ) ≤ ((n : ℝ) + 2) ^ 5 ∧ cfg.s n ≤ n ∧ 0 < theta n ∧
      n * ((n + cfg.L n - 1) / cfg.L n) ≤ 2 * cfg.Rp n ∧
      (n : ℝ) ^ 2 + (cfg.tau n : ℝ) * (n : ℝ) ^ 2 / (cfg.L n : ℝ) +
          C3 * (n : ℝ) ^ 3 * Real.log ((n : ℝ) + 2) / (cfg.Rp n : ℝ) +
          C3 * (n : ℝ) ^ 4 * Real.log ((n : ℝ) + 2) / ((cfg.L n : ℝ) * (cfg.Rp n : ℝ)) ≤
        2 * (n : ℝ) ^ 2 ∧
      2 * (cfg.K n : ℝ) * (2 * (n : ℝ) ^ 2) ≤ (theta n : ℝ) := by
  obtain ⟨M, hMge⟩ : ∃ M : ℕ, 4 * C3 + 10 ≤ (M : ℝ) :=
    ⟨⌈4 * C3⌉₊ + 10, by push_cast; have := Nat.le_ceil (4 * C3); linarith⟩
  refine ⟨2 ^ M, ?_⟩
  intro cfg ha hc' hK n hn
  have hM10 : 10 ≤ M := by
    have : (10 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn
  have hGM : M ≤ lg n := lg_big n M hn
  clear hn
  obtain ⟨hr1, hr1n, -, -, h3, h13, h3n⟩ := asymp_roots a c n hc hac hn1
  obtain ⟨hℓG, -, hGW, hℓ0⟩ := lg_facts n
  have hR1nat : 1 ≤ rootP n (c - 2 * a) (2 * c) := by exact_mod_cast hr1
  have hR3nat : 1 ≤ rootP n (3 * c + 2 * a) (2 * c) := by
    have : (0 : ℝ) < rootP n (3 * c + 2 * a) (2 * c) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have : 0 < rootP n (3 * c + 2 * a) (2 * c) := by exact_mod_cast this
    omega
  have htauN : cfg.tau n = rootP n (c - 2 * a) (2 * c) * lg n ^ 2 := by
    simp only [Cfg.tau, ha, hc', max_eq_right hR1nat]
  have hLN : cfg.L n = 6 * (rootP n (c - 2 * a) (2 * c) * lg n ^ 2) := by
    simp only [Cfg.L, htauN]
  have hRpN : cfg.Rp n = rootP n (3 * c + 2 * a) (2 * c) * lg n ^ 3 := by
    simp only [Cfg.Rp, ha, hc']
  have hKN : cfg.K n = 5 * lg n := by simp only [Cfg.K, hK]
  have hsN : cfg.s n ≤ n := by simp only [Cfg.s]; exact min_le_right _ _
  have hLpos : 0 < cfg.L n := cfg.L_pos n
  have htaupos : 0 < cfg.tau n := cfg.tau_pos n
  have hqL : (n + cfg.L n - 1) / cfg.L n * cfg.L n ≤ n + cfg.L n := by
    have := Nat.div_mul_le_self (n + cfg.L n - 1) (cfg.L n); omega
  rw [htauN] at htaupos ⊢
  rw [hLN] at hLpos hqL ⊢
  rw [hRpN, hKN]
  unfold theta
  have hG10 : 10 ≤ lg n := le_trans hM10 hGM
  have hg10 : (10 : ℝ) ≤ lg n := by exact_mod_cast hG10
  have hgM : (M : ℝ) ≤ lg n := by exact_mod_cast hGM
  generalize rootP n (c - 2 * a) (2 * c) = R1 at *
  generalize rootP n (3 * c + 2 * a) (2 * c) = R3 at *
  generalize lg n = G at *
  generalize Real.log ((n : ℝ) + 2) = ℓ at *
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨hn1, htaupos, hLpos, by omega, ?_, ?_, hsN, ?_, ?_, ?_, ?_⟩
  · have : 8 ≤ G ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ G ^ 3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith
  · push_cast
    have hG3 : (G : ℝ) ^ 3 ≤ ((n : ℝ) + 2) ^ 3 := by gcongr
    have hR3n : (R3 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    calc (R3 : ℝ) * (G : ℝ) ^ 3 ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 3 := by
          gcongr
      _ = ((n : ℝ) + 2) ^ 5 := by ring
  · exact Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hn1 2)) (pow_pos (by omega) 2)
  · exact hsize_core n _ _ R1 R3 G rfl hqL (by omega) hR1nat hR3nat h3 h13
  · push_cast
    have hr3pos : (0 : ℝ) < R3 := by exact_mod_cast hR3nat
    have hr1pos : (0 : ℝ) < R1 := by exact_mod_cast hR1nat
    have hC3G : 4 * C3 ≤ (G : ℝ) ^ 2 := by nlinarith
    exact l43_core C3 n ℓ R1 R3 G hC3 hN1 hℓ0 hℓG hr1pos hr3pos h3 h13 hC3G (by linarith)
  · push_cast
    have hN2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hg10 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * G)
    nlinarith

end RS3_F4

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant in
theorem solution (a c : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (H κ : ℕ) (d : ℝ) (hd : 0 < d)
    (C3 C11 : ℝ) (hC3 : 0 < C3) (hC11 : 0 < C11) :
    ∃ (cK cJ cA D n1 : ℕ), 1 ≤ D ∧ ∀ cfg : Cfg, cfg.a = a → cfg.c = c → cfg.cK = cK →
      cfg.cJ = cJ → cfg.cA = cA → cfg.D = D → ∀ n : ℕ, n1 ≤ n →
      1 ≤ n ∧ 1 ≤ cfg.tau n ∧ 1 ≤ cfg.L n ∧ 4 * cfg.tau n ≤ cfg.L n ∧ 2 ≤ cfg.Rp n ∧
      (cfg.Rp n : ℝ) ≤ ((n : ℝ) + 2) ^ 5 ∧ cfg.s n ≤ n ∧ 0 < theta n ∧
      n * ((n + cfg.L n - 1) / cfg.L n) ≤ 2 * cfg.Rp n ∧
      (n : ℝ) ^ 2 + (cfg.tau n : ℝ) * (n : ℝ) ^ 2 / (cfg.L n : ℝ) +
          C3 * (n : ℝ) ^ 3 * Real.log ((n : ℝ) + 2) / (cfg.Rp n : ℝ) +
          C3 * (n : ℝ) ^ 4 * Real.log ((n : ℝ) + 2) / ((cfg.L n : ℝ) * (cfg.Rp n : ℝ)) ≤
        2 * (n : ℝ) ^ 2 ∧
      2 * (cfg.K n : ℝ) * (2 * (n : ℝ) ^ 2) ≤ (theta n : ℝ) ∧
      (n : ℝ) ^ 2 * Real.exp (-((cfg.tau n : ℝ) * (cfg.s n : ℝ) / (n : ℝ))) +
          (cfg.J n : ℝ) * (1 / 2 : ℝ) ^ cfg.NA n +
          (2 * H * ((n : ℝ) + 2) ^ κ + 1) *
            (2 * (C11 * (cfg.s n : ℝ) * (n : ℝ) * Real.log ((n : ℝ) + 2) / (cfg.Rp n : ℝ) +
              C11 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((cfg.Rp n : ℝ) * (cfg.tau n : ℝ)) +
              2 * (cfg.tau n : ℝ) * ((2 * cfg.tau n : ℝ) / (cfg.L n : ℝ)) ^ cfg.K n)) ^ cfg.J n +
          (cfg.J n : ℝ) * (cfg.K n : ℝ) * (cfg.L n : ℝ) *
            (2 * (cfg.Rp n : ℝ) + 2) ^ (-((D : ℝ) - 1)) ≤
        ((n : ℝ) + 2) ^ (-d) := by
  obtain ⟨n1, h1⟩ := RS3_F4.rest a c hc hac C3 hC3
  obtain ⟨n2, h2⟩ := RS3_F4.asymp_sum a c hc hac H κ d C11 hC11
  refine ⟨5, 1, ⌈d⌉₊ + 2, ⌈d⌉₊ + 7, max n1 n2, by omega, ?_⟩
  intro cfg ha hc' hK hJ hA hD n hn
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
    h1 cfg ha hc' hK n (le_trans (le_max_left _ _) hn)
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
    h2 cfg ha hc' hK hJ hA hD n (le_trans (le_max_right _ _) hn)⟩
