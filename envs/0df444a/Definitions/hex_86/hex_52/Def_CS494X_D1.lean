-- Prove2me | Definitions.hex_86.hex_52.Def_CS494X_D1
-- name    : CS494X_D1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:38:14.040546+00:00
-- url     : https://prove2.me/theorems/86522325-b7b6-5294-a206-01585d785add
-- title:
--   Catalytic sorting machine library, part D1
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_07.hex_69.Def_CS494X_P1b
import Definitions.hex_0c.hex_2a.Def_CS494X_EVa
import Definitions.hex_2c.hex_43.Def_CS494X_EVc

section
set_option autoImplicit false
namespace CS494S.RCP
open CS494S.Sort
theorem cs_mono_step (c k : ℕ) : Net.cs c k ≤ Net.cs (c + 1) k := by
  induction k with
  | zero => simp [Net.cs]
  | succ k ih => simp only [Net.cs]; omega
theorem cs_succ_le (c k : ℕ) : Net.cs (c + 1) k ≤ Net.cs c k + 2 ^ k := by
  induction k with
  | zero => simp [Net.cs]
  | succ k ih =>
    simp only [Net.cs]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h1 : 0 < 2 ^ k := by positivity
    rw [h2]
    generalize 2 ^ k = t at *
    omega
theorem cs_le_mul (c k : ℕ) : Net.cs c k ≤ c * 2 ^ k := by
  induction k with
  | zero => simp [Net.cs]
  | succ k ih =>
    simp only [Net.cs]
    have h2 : c * 2 ^ (k + 1) = 2 * (c * 2 ^ k) := by ring
    rw [h2]
    generalize c * 2 ^ k = t at *
    omega
theorem cs_lower (c k : ℕ) (hc : 4 ≤ c) : 5 ^ k * (c - 2) ≤ 4 ^ k * (Net.cs c k - 2) := by
  induction k with
  | zero => simp [Net.cs]
  | succ k ih =>
    have hA : 4 ≤ Net.cs c k := le_trans hc (cs_ge c k)
    have hstep : 5 * (Net.cs c k - 2) ≤ 4 * (Net.cs c (k + 1) - 2) := by
      simp only [Net.cs]; omega
    calc 5 ^ (k + 1) * (c - 2) = 5 * (5 ^ k * (c - 2)) := by ring
      _ ≤ 5 * (4 ^ k * (Net.cs c k - 2)) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ k * (5 * (Net.cs c k - 2)) := by ring
      _ ≤ 4 ^ k * (4 * (Net.cs c (k + 1) - 2)) := Nat.mul_le_mul_left _ hstep
      _ = 4 ^ (k + 1) * (Net.cs c (k + 1) - 2) := by ring
theorem c0_ge (n : ℕ) : 4 ≤ c0of n := (Nat.find_spec (c0_exists n (Kof n))).1
theorem c0_spec (n : ℕ) : Nat.log 2 n < Net.cs (c0of n) (Kof n) :=
  (Nat.find_spec (c0_exists n (Kof n))).2
theorem c0_min (n : ℕ) (h : 4 < c0of n) : Net.cs (c0of n - 1) (Kof n) ≤ Nat.log 2 n := by
  have hlt : c0of n - 1 < c0of n := by omega
  have := Nat.find_min (c0_exists n (Kof n)) hlt
  push Not at this
  exact this (by omega)
theorem c0_bound (n : ℕ) : 5 ^ Kof n * (c0of n - 4) ≤ 4 ^ Kof n * Nat.log 2 n := by
  rcases Nat.lt_or_ge 4 (c0of n) with h | h
  · have h1 := cs_lower (c0of n - 1) (Kof n) (by omega)
    have h2 := c0_min n h
    calc 5 ^ Kof n * (c0of n - 4) ≤ 5 ^ Kof n * (c0of n - 1 - 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4 ^ Kof n * (Net.cs (c0of n - 1) (Kof n) - 2) := h1
      _ ≤ 4 ^ Kof n * Nat.log 2 n := Nat.mul_le_mul_left _ (by omega)
  · have : c0of n - 4 = 0 := by omega
    simp [this]
theorem lN_le (n : ℕ) : Net.cs (c0of n) (Kof n) ≤ Nat.log 2 n + 4 * 2 ^ Kof n := by
  rcases Nat.lt_or_ge 4 (c0of n) with h | h
  · have h1 := cs_succ_le (c0of n - 1) (Kof n)
    have h2 := c0_min n h
    have : c0of n - 1 + 1 = c0of n := by omega
    rw [this] at h1
    have : 0 < 2 ^ Kof n := by positivity
    omega
  · have h4 : c0of n = 4 := le_antisymm h (c0_ge n)
    rw [h4]
    have := cs_le_mul 4 (Kof n)
    omega
theorem c0_le_lN (n : ℕ) : c0of n ≤ Net.cs (c0of n) (Kof n) := cs_ge _ _
theorem n_lt_N (n : ℕ) : n < 2 ^ Net.cs (c0of n) (Kof n) := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (c0_spec n))
theorem N_le (n : ℕ) (hn : 0 < n) :
    2 ^ Net.cs (c0of n) (Kof n) ≤ n * 2 ^ (4 * 4 ^ Kof n) := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ Kof n ≤ 4 ^ Kof n := Nat.pow_le_pow_left (by norm_num) _
  calc 2 ^ Net.cs (c0of n) (Kof n) ≤ 2 ^ (Nat.log 2 n + 4 * 4 ^ Kof n) :=
        Nat.pow_le_pow_right (by norm_num) (by have := lN_le n; omega)
    _ = 2 ^ Nat.log 2 n * 2 ^ (4 * 4 ^ Kof n) := by rw [pow_add]
    _ ≤ n * 2 ^ (4 * 4 ^ Kof n) := Nat.mul_le_mul_right _ h1
theorem sixteen_K (n : ℕ) : 16 ^ Kof n ≤ Nat.log 2 n + 1 := by
  unfold Kof
  rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h | h
  · rw [h]; simp
  · have h1 : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
    have h2 : 16 ^ (Nat.log 2 (Nat.log 2 n) / 4) = 2 ^ (4 * (Nat.log 2 (Nat.log 2 n) / 4)) := by
      rw [pow_mul]; norm_num
    rw [h2]
    have h3 : 2 ^ (4 * (Nat.log 2 (Nat.log 2 n) / 4)) ≤ 2 ^ Nat.log 2 (Nat.log 2 n) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
theorem four_K_sq (n : ℕ) : 4 ^ Kof n * 4 ^ Kof n ≤ Nat.log 2 n + 1 := by
  have : 4 ^ Kof n * 4 ^ Kof n = (4 * 4) ^ Kof n := by rw [← mul_pow]
  rw [this, show (4 * 4 : ℕ) = 16 by norm_num]; exact sixteen_K n
theorem four_K_le (n : ℕ) : 4 ^ Kof n ≤ Nat.log 2 n + 1 := by
  have h := four_K_sq n
  have : 1 ≤ 4 ^ Kof n := Nat.one_le_pow _ _ (by norm_num)
  nlinarith
theorem K_le (n : ℕ) : Kof n + 1 ≤ Nat.log 2 n + 1 := by
  have h1 : Kof n < 4 ^ Kof n := Nat.lt_pow_self (by norm_num)
  have := four_K_le n
  omega
theorem lq_spec (n b : ℕ) : b + 1 ≤ 2 ^ lqof n b * 2 ^ lqof n b * Wof n b :=
  Nat.find_spec (lq_exists b (Wof n b) (by unfold Wof Lof; omega))
theorem lq_min (n b : ℕ) :
    2 ^ lqof n b * 2 ^ lqof n b * Wof n b ≤ 4 * (b + 1) + Wof n b := by
  rcases Nat.eq_zero_or_pos (lqof n b) with h | h
  · rw [h]; simp
  · have hlt : lqof n b - 1 < lqof n b := by omega
    have hm := Nat.find_min (lq_exists b (Wof n b) (by unfold Wof Lof; omega)) hlt
    push Not at hm
    have e : 2 ^ lqof n b = 2 * 2 ^ (lqof n b - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    have : 2 * 2 ^ (lqof n b - 1) * (2 * 2 ^ (lqof n b - 1)) * Wof n b =
        4 * (2 ^ (lqof n b - 1) * 2 ^ (lqof n b - 1) * Wof n b) := by ring
    rw [this]
    omega
theorem MW_le (W : ℕ) (hW : 0 < W) : 2 ^ (Nat.log 2 W + 1) ≤ 2 * W := by
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (show W ≠ 0 by omega)
  omega
theorem X_le (n b : ℕ) :
    2 ^ lxof n b ≤ 2 ^ lqof n b * 2 ^ lqof n b + 2 ^ (Nat.log 2 (Wof n b) + 1) := by
  unfold lxof
  rcases le_total (2 * lqof n b) (Nat.log 2 (Wof n b) + 1) with h | h
  · rw [max_eq_right h]; exact Nat.le_add_left _ _
  · rw [max_eq_left h]
    have : 2 ^ (2 * lqof n b) = 2 ^ lqof n b * 2 ^ lqof n b := by rw [two_mul, pow_add]
    rw [this]
    exact Nat.le_add_right _ _
end CS494S.RCP
end

section
set_option autoImplicit false
namespace CS494S.RCN
open CatalyticSorting494.Sorting CS494S.Sort CS494S.RCP
theorem pw_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
theorem W16 (n b : ℕ) : 16 ≤ Wof n b := by unfold Wof Lof; omega
theorem nb_lt (n b : ℕ) : n + b < 2 ^ Lof n b :=
  Nat.lt_pow_succ_log_self (by norm_num) (n + b)
theorem log_n_le (n b : ℕ) : Nat.log 2 n + 1 ≤ Lof n b := by
  have := Nat.log_mono_right (b := 2) (show n ≤ n + b by omega)
  unfold Lof; omega
theorem Q2_le (n b : ℕ) (hb : 0 < b) : 2 ^ lqof n b * 2 ^ lqof n b ≤ 2 * b := by
  have h := lq_min n b
  have hW := W16 n b
  by_contra hc
  push Not at hc
  have h1 : (2 * b + 1) * Wof n b ≤ 2 ^ lqof n b * 2 ^ lqof n b * Wof n b :=
    Nat.mul_le_mul_right _ hc
  have h2 : 16 * b ≤ b * Wof n b := by
    have := Nat.mul_le_mul_left b hW; rw [Nat.mul_comm] at this; omega
  have e : (2 * b + 1) * Wof n b = 2 * (b * Wof n b) + Wof n b := by ring
  omega
theorem two_lq_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) : 2 * lqof n b ≤ Lof n b := by
  have h1 := Q2_le n b hb
  have h2 := nb_lt n b
  have e : 2 ^ lqof n b * 2 ^ lqof n b = 2 ^ (2 * lqof n b) := by rw [two_mul, pow_add]
  by_contra hc
  push Not at hc
  have h3 : 2 ^ (Lof n b + 1) ≤ 2 ^ (2 * lqof n b) := pw_le (by omega)
  have e2 : 2 ^ (Lof n b + 1) = 2 * 2 ^ Lof n b := by rw [pow_succ]; ring
  omega
theorem logW_lt (n b : ℕ) : Nat.log 2 (Wof n b) < Lof n b + 4 := by
  apply Nat.log_lt_of_lt_pow (by have := W16 n b; omega)
  have h : Lof n b < 2 ^ Lof n b := Nat.lt_two_pow_self
  have e : 2 ^ (Lof n b + 4) = 16 * 2 ^ Lof n b := by rw [pow_add]; ring
  rw [e]; unfold Wof; omega
theorem W_lt_MW (W : ℕ) : W < 2 ^ (Nat.log 2 W + 1) := Nat.lt_pow_succ_log_self (by norm_num) W
theorem logW_lt_W (n b : ℕ) : Nat.log 2 (Wof n b) < Wof n b :=
  Nat.log_lt_of_lt_pow (by have := W16 n b; omega) Nat.lt_two_pow_self
theorem c0_small (n : ℕ) : c0of n ≤ 4 ∨ c0of n ≤ Nat.log 2 n + 1 := by
  rcases Nat.lt_or_ge 4 (c0of n) with h | h
  · right
    have h1 := c0_min n h
    have h2 := cs_ge (c0of n - 1) (Kof n)
    omega
  · left; exact h
theorem ok_of (n b : ℕ) (hn : 0 < n) (hb : 0 < b) : (prmOf n b).Ok := by
  have hW := W16 n b
  have hmx : Nat.log 2 (Wof n b) + 1 ≤ lxof n b := by unfold lxof; exact le_max_right _ _
  have hqx : 2 * lqof n b ≤ lxof n b := by unfold lxof; exact le_max_left _ _
  refine ⟨hn, ?_, c0_ge n, c0_le_lN n, ?_, ?_, ?_, ?_, ?_⟩
  · show n ≤ 2 ^ Net.cs (c0of n) (Kof n)
    exact (n_lt_N n).le
  · show b + 1 ≤ 2 ^ lqof n b * 2 ^ lqof n b * Wof n b
    exact lq_spec n b
  · show 4 ≤ Wof n b
    omega
  · show 2 ^ lqof n b * 2 ^ lqof n b ≤ 2 ^ lxof n b
    rw [← pow_add, ← two_mul]
    exact pw_le hqx
  · show Wof n b ≤ 2 ^ lxof n b
    exact (W_lt_MW (Wof n b)).le.trans (pw_le hmx)
  · show max (max 2 (lqof n b + 1)) (max (c0of n + 1) (Nat.log 2 (Wof n b) + 1)) ≤ Wof n b
    have h1 : lqof n b + 1 ≤ Wof n b := by
      have := two_lq_le n b hn hb
      have : 1 ≤ Lof n b := by unfold Lof; omega
      unfold Wof; omega
    have h2 : c0of n + 1 ≤ Wof n b := by
      have a1 := c0_le_lN n
      have a2 := lN_le n
      have a3 : 2 ^ Kof n ≤ 4 ^ Kof n := Nat.pow_le_pow_left (by norm_num) _
      have a4 := four_K_le n
      have a5 := log_n_le n b
      unfold Wof; omega
    have h3 := logW_lt_W n b
    simp only [max_le_iff]
    omega
theorem e8 {E F : ℕ} (h : E + 3 ≤ F) : 8 * 2 ^ E ≤ 2 ^ F := by
  calc 8 * 2 ^ E = 2 ^ (E + 3) := by rw [pow_add]; ring
    _ ≤ 2 ^ F := pw_le h
theorem capAbs (F m lN c0 lx lq d nb W κ D : ℕ)
    (hnb : 8 * nb < 2 ^ F) (hκ : κ ≤ 2 ^ m) (hD : D + 1 ≤ 2 ^ d) (hq : 2 * lq ≤ lx)
    (hm : m ≤ lx) (hWm : W < 2 ^ m)
    (hA : 2 * m + lN + c0 + lx + d + 12 ≤ F) (hB : m + d + lN + 2 * c0 + 4 ≤ F)
    (hC : m + 6 ≤ F) :
    nb + (2 ^ m * (16 * κ * 2 ^ (lN + c0 + 5 + lx) * (D + 1) +
      (D + 1) * (4 * 2 ^ (lN + c0 + 5 + lx) + 2 ^ lN * 2 ^ c0 *
        (2 ^ lx * 2 ^ m + 8 * (2 ^ lq * 2 ^ lq) + 2 ^ m * 2 ^ m + 2 * 2 ^ c0))) + 8 * W) <
      2 ^ F := by
  set S := 2 ^ (lN + c0 + 5 + lx) with hS
  set D1 := D + 1 with hD1
  have e : 2 ^ m * (16 * κ * S * D1 + D1 * (4 * S + 2 ^ lN * 2 ^ c0 *
        (2 ^ lx * 2 ^ m + 8 * (2 ^ lq * 2 ^ lq) + 2 ^ m * 2 ^ m + 2 * 2 ^ c0))) =
      2 ^ m * (16 * κ * S * D1) + 2 ^ m * (D1 * (4 * S)) +
        2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 ^ lx * 2 ^ m))) +
        2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (8 * (2 ^ lq * 2 ^ lq)))) +
        2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 ^ m * 2 ^ m))) +
        2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 * 2 ^ c0))) := by ring
  have t1 : 8 * (2 ^ m * (16 * κ * S * D1)) ≤ 2 ^ F := by
    calc 8 * (2 ^ m * (16 * κ * S * D1)) ≤ 8 * (2 ^ m * (16 * 2 ^ m * S * 2 ^ d)) := by gcongr
      _ = 8 * 2 ^ (2 * m + lN + c0 + lx + d + 9) := by rw [hS]; ring
      _ ≤ 2 ^ F := e8 (by omega)
  have t2 : 8 * (2 ^ m * (D1 * (4 * S))) ≤ 2 ^ F := by
    calc 8 * (2 ^ m * (D1 * (4 * S))) ≤ 8 * (2 ^ m * (2 ^ d * (4 * S))) := by gcongr
      _ = 8 * 2 ^ (m + lN + c0 + lx + d + 7) := by rw [hS]; ring
      _ ≤ 2 ^ F := e8 (by omega)
  have t3 : 8 * (2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 ^ lx * 2 ^ m)))) ≤ 2 ^ F := by
    calc 8 * (2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 ^ lx * 2 ^ m)))) ≤
          8 * (2 ^ m * (2 ^ d * (2 ^ lN * 2 ^ c0 * (2 ^ lx * 2 ^ m)))) := by gcongr
      _ = 8 * 2 ^ (2 * m + lN + c0 + lx + d) := by ring
      _ ≤ 2 ^ F := e8 (by omega)
  have t4 : 8 * (2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (8 * (2 ^ lq * 2 ^ lq))))) ≤ 2 ^ F := by
    calc 8 * (2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (8 * (2 ^ lq * 2 ^ lq))))) ≤
          8 * (2 ^ m * (2 ^ d * (2 ^ lN * 2 ^ c0 * (8 * (2 ^ lq * 2 ^ lq))))) := by gcongr
      _ = 8 * 2 ^ (m + lN + c0 + 2 * lq + d + 3) := by ring
      _ ≤ 2 ^ F := e8 (by omega)
  have t5 : 8 * (2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 ^ m * 2 ^ m)))) ≤ 2 ^ F := by
    calc 8 * (2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 ^ m * 2 ^ m)))) ≤
          8 * (2 ^ m * (2 ^ d * (2 ^ lN * 2 ^ c0 * (2 ^ m * 2 ^ m)))) := by gcongr
      _ = 8 * 2 ^ (3 * m + lN + c0 + d) := by ring
      _ ≤ 2 ^ F := e8 (by omega)
  have t6 : 8 * (2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 * 2 ^ c0)))) ≤ 2 ^ F := by
    calc 8 * (2 ^ m * (D1 * (2 ^ lN * 2 ^ c0 * (2 * 2 ^ c0)))) ≤
          8 * (2 ^ m * (2 ^ d * (2 ^ lN * 2 ^ c0 * (2 * 2 ^ c0)))) := by gcongr
      _ = 8 * 2 ^ (m + lN + 2 * c0 + d + 1) := by ring
      _ ≤ 2 ^ F := e8 (by omega)
  have t7 : 8 * (8 * W) ≤ 2 ^ F := by
    have : 8 * (8 * 2 ^ m) ≤ 2 ^ F := by
      calc 8 * (8 * 2 ^ m) = 8 * 2 ^ (m + 3) := by rw [pow_add]; ring
        _ ≤ 2 ^ F := e8 (by omega)
    have : 8 * (8 * W) ≤ 8 * (8 * 2 ^ m) := by gcongr
    omega
  rw [e]
  omega
theorem D_le (K : ℕ) : 19 * 4 ^ K + 1 + 1 ≤ 2 ^ (5 + 2 * K) := by
  have e : 2 ^ (5 + 2 * K) = 32 * 4 ^ K := by rw [pow_add, pow_mul]; norm_num
  have : 1 ≤ 4 ^ K := Nat.one_le_pow _ _ (by norm_num)
  omega
theorem kap_le (m : ℕ) (hm : 1 ≤ m) : max 2 m ≤ 2 ^ m := by
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pw_le hm
  exact max_le h2 h1.le
theorem capC_lt_of (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (h4 : 4 ≤ n + b) :
    capC n b < 2 ^ Wof n b := by
  have hc : (prmOf n b).c0 ≤ (prmOf n b).lN := c0_le_lN n
  have hsz := (prmOf n b).sz_eq hc
  have hNP := (prmOf n b).NP_eq hc
  set L := Lof n b with hL
  set a := Nat.log 2 n with ha
  have hL3 : 3 ≤ L := by
    have : 2 ≤ Nat.log 2 (n + b) := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    rw [hL]; unfold Lof; omega
  have haL : a + 1 ≤ L := log_n_le n b
  have hmL := logW_lt n b
  have hlq := two_lq_le n b hn hb
  have hlx : lxof n b ≤ L + 4 := by unfold lxof; exact max_le (by omega) (by omega)
  have hmx : Nat.log 2 (Wof n b) + 1 ≤ lxof n b := by unfold lxof; exact le_max_right _ _
  have hqx : 2 * lqof n b ≤ lxof n b := by unfold lxof; exact le_max_left _ _
  have hcN := c0_le_lN n
  have hc0 := c0_small n
  have hWL : Wof n b = 16 * L := rfl
  have hK : (Kof n = 0 ∧ Net.cs (c0of n) (Kof n) = c0of n) ∨
      (1 ≤ Kof n ∧ Net.cs (c0of n) (Kof n) ≤ 5 * a + 4 ∧ 15 ≤ a ∧ Kof n ≤ a + 1) := by
    rcases Nat.eq_zero_or_pos (Kof n) with h0 | h0
    · left; refine ⟨h0, ?_⟩; rw [h0]; rfl
    · right
      have a1 := lN_le n
      have a2 : 2 ^ Kof n ≤ 4 ^ Kof n := Nat.pow_le_pow_left (by norm_num) _
      have a3 := four_K_le n
      have a4 := sixteen_K n
      have a5 : 16 ≤ 16 ^ Kof n := by
        calc 16 = 16 ^ 1 := by norm_num
          _ ≤ 16 ^ Kof n := Nat.pow_le_pow_right (by norm_num) h0
      have a6 : Kof n < 4 ^ Kof n := Nat.lt_pow_self (by norm_num)
      refine ⟨h0, by omega, by omega, by omega⟩
  have hnb : 8 * (n * b) < 2 ^ Wof n b := by
    have h1 : n + b < 2 ^ L := nb_lt n b
    have h2 : n * b < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' (by omega) (by omega)
    have h3 : 8 * (2 ^ L * 2 ^ L) ≤ 2 ^ Wof n b := by
      calc 8 * (2 ^ L * 2 ^ L) = 8 * 2 ^ (2 * L) := by rw [two_mul, pow_add]
        _ ≤ 2 ^ Wof n b := e8 (by omega)
    omega
  have h := capAbs (Wof n b) (Nat.log 2 (Wof n b) + 1) (Net.cs (c0of n) (Kof n)) (c0of n)
    (lxof n b) (lqof n b) (5 + 2 * Kof n) (n * b) (Wof n b) (max 2 (Nat.log 2 (Wof n b) + 1))
    (19 * 4 ^ Kof n + 1) hnb (kap_le _ (by omega)) (D_le _) hqx hmx (W_lt_MW _)
    (by rcases hK with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩ <;> rcases hc0 with c | c <;> omega)
    (by rcases hK with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩ <;> rcases hc0 with c | c <;> omega)
    (by omega)
  unfold capC baseOf evalSpace Prm.HP Prm.HPL
  dsimp only
  rw [hsz, hNP]
  exact h
theorem regC_cases (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) :
    4 ≤ n + b := by
  by_contra hc
  push Not at hc
  apply hreg
  have hl2 : Nat.log 2 2 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hl3 : Nat.log 2 3 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  rcases (show n = 1 ∨ n = 2 by omega) with h1 | h1
  · subst h1
    have : 1 ≤ Nat.log 2 (1 + b) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    show 3 * (1 + 1) * (Nat.log 2 (1 + 1) + 2) ≤ 16 * (Nat.log 2 (1 + b) + 1)
    rw [hl2]; omega
  · subst h1
    have : 1 ≤ Nat.log 2 (2 + b) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    show 3 * (2 + 1) * (Nat.log 2 (2 + 1) + 2) ≤ 16 * (Nat.log 2 (2 + b) + 1)
    rw [hl3]; omega
end CS494S.RCN
end

section
set_option autoImplicit false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort
theorem prmOf_ok' (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) :
    (prmOf n b).Ok :=
  RCN.ok_of n b hn hb
theorem capC_lt' (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) :
    capC n b < 2 ^ Wof n b := by
  exact RCN.capC_lt_of n b hn hb (RCN.regC_cases n b hn hb hreg)
theorem cap_ge (n b : ℕ) :
    baseOf n b + 8 * Wof n b ≤ capC n b ∧ 2 ^ (prmOf n b).LS ≤ capC n b ∧
      (prmOf n b).HP ≤ capC n b ∧ Wof n b * 2 ^ (prmOf n b).LS ≤ capC n b := by
  have hW : (prmOf n b).W = Wof n b := rfl
  have e : capC n b = baseOf n b + (2 ^ (Nat.log 2 (Wof n b) + 1) *
      (16 * (prmOf n b).kap * 2 ^ (prmOf n b).LS * ((prmOf n b).depth + 1) + (prmOf n b).HP) +
      8 * Wof n b) := by unfold capC evalSpace; rfl
  have h1 : 1 ≤ 2 ^ (Nat.log 2 (Wof n b) + 1) := Nat.one_le_two_pow
  have hk : 1 ≤ (prmOf n b).kap := by unfold Prm.kap; omega
  have hWM : Wof n b < 2 ^ (Nat.log 2 (Wof n b) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [e]
  generalize 2 ^ (Nat.log 2 (Wof n b) + 1) = M at *
  generalize (prmOf n b).kap = K at *
  generalize 2 ^ (prmOf n b).LS = A at *
  generalize (prmOf n b).depth = D at *
  generalize (prmOf n b).HP = H at *
  have h2 : A ≤ 16 * K * A * (D + 1) := by
    have : 1 ≤ 16 * K * (D + 1) := by nlinarith
    nlinarith
  have h3 : 16 * K * A * (D + 1) + H ≤ M * (16 * K * A * (D + 1) + H) := by nlinarith
  have h4 : Wof n b * A ≤ M * (16 * K * A * (D + 1) + H) := by
    have : Wof n b * A ≤ M * A := Nat.mul_le_mul_right _ hWM.le
    nlinarith
  refine ⟨by omega, by omega, by omega, by omega⟩
structure Bnds (n b : ℕ) : Prop where
  ok : (prmOf n b).Ok
  cap : capC n b < 2 ^ Wof n b
  room : baseOf n b + 8 * Wof n b ≤ capC n b
  szc : 2 ^ (prmOf n b).LS ≤ capC n b
  hpc : (prmOf n b).HP ≤ capC n b
  wsz : Wof n b * 2 ^ (prmOf n b).LS ≤ capC n b
theorem _root_.CS494S.InvC.bnds {n b : ℕ} {st : St} (h : InvC n b st) : Bnds n b :=
  have hc := cap_ge n b
  ⟨h.ok, capC_lt' n b h.n_pos h.b_pos h.creg, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CS494S.EV CS494S.EVA
def dshr (d a k : Wd) : Prog := seqs [
  .op (.add 62 20 k), .op (.setDA 62), .op (.loadD 61),
  .op (.setDA 20), .op (.loadD 60),
  .op (.setDA 62), .op (.zero 63), .op (.storeD 63),
  .op (.setDA 20), .op (.storeD a),
  .op (.setDA 62), .op (.loadD 63),
  .op (.storeD 61), .op (.setDA 20), .op (.storeD 60), .op (.copy d 63)]
def dshl (d a k : Wd) : Prog := seqs [
  .op (.add 62 20 k), .op (.setDA 62), .op (.loadD 61),
  .op (.setDA 20), .op (.loadD 60),
  .op (.zero 63), .op (.storeD 63),
  .op (.setDA 62), .op (.storeD a),
  .op (.setDA 20), .op (.loadD 63),
  .op (.setDA 62), .op (.storeD 61), .op (.setDA 20), .op (.storeD 60), .op (.copy d 63)]
def TS (i : Wd) : Prop := 60 ≤ i.val ∧ i.val < 64
def mulB (d a c : Wd) : Prog :=
  .seq (seqs [.op (.copy 56 c), .op (.copy 57 a), .op (.zero d), .op (.nez 55 56)])
    (.loop 55 (.seq (.ite 56 (.op (.add d d 57)) (.op (.copy 57 57)))
      (seqs [.op (.add 57 57 57), .op (.shr 56 56), .op (.nez 55 56)])))
def TM (i : Wd) : Prop := 55 ≤ i.val ∧ i.val < 58
section
variable (x : List Bool) (W S : ℕ)
def MPost (T : Wd → Prop) (d : Wd) (v : ℕ) (st st' : St) : Prop :=
  st'.w d = v ∧ (∀ i : Wd, i ≠ d → ¬ T i → st'.w i = st.w i) ∧ (∀ i : Wd, T i → st'.w i < 2 ^ W) ∧
    st'.dirty = st.dirty ∧ st'.stk = st.stk ∧ st'.ia = st.ia
theorem dshr_spec (d a k : Wd) (ha : ¬ TS a) (hk : ¬ TS k) (st : St)
    (hA : st.w a < 2 ^ W) (hlen : st.w 20 + st.w k + W ≤ st.dirty.length)
    (hlt : st.dirty.length < 2 ^ W) :
    Fw x W S (dshr d a k) st (fun st' => MPost W TS d (st.w a >>> st.w k) st st' ∧
      st'.da = st.w 20) (16 * opCost W S) := by
  unfold TS at ha hk
  refine ⟨_, _, run_seqs (x := x) (W := W) (S := S) (os := [.add 62 20 k, .setDA 62,
      .loadD 61, .setDA 20, .loadD 60, .setDA 62, .zero 63, .storeD 63, .setDA 20,
      .storeD a, .setDA 62, .loadD 63, .storeD 61, .setDA 20, .storeD 60, .copy d 63])
      rfl (by simp) st, ?_, le_rfl⟩
  have hm : (st.w 20 + st.w k) % 2 ^ W = st.w 20 + st.w k := Nat.mod_eq_of_lt (by omega)
  have ha1 : a ≠ 60 := ne_of_val (by omega)
  have ha2 : a ≠ 61 := ne_of_val (by omega)
  have ha3 : a ≠ 62 := ne_of_val (by omega)
  have ha4 : a ≠ 63 := ne_of_val (by omega)
  simp [MPost, applyAll_cons, applyAll_nil, Op.apply, hm, ha1, ha2, ha3, ha4, shr_restore]
  refine ⟨shr_tape _ _ _ _ hA (by omega), ?_, ?_⟩
  · intro i hi hi'
    unfold TS at hi'
    have e1 : i ≠ 60 := ne_of_val (by omega)
    have e2 : i ≠ 61 := ne_of_val (by omega)
    have e3 : i ≠ 62 := ne_of_val (by omega)
    have e4 : i ≠ 63 := ne_of_val (by omega)
    simp [hi, e1, e2, e3, e4]
  · intro i hi
    unfold TS at hi
    have h4 : i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by
      rcases i with ⟨v, hv⟩
      simp only [Fin.ext_iff, Fin.val_ofNat] at hi ⊢
      omega
    rcases h4 with rfl | rfl | rfl | rfl <;> simp only [reduceCtorEq, Fin.reduceEq, if_false, if_true] <;> (try split_ifs) <;>
      first | exact rdBits_lt _ _ _ | exact Nat.zero_lt_two_pow _ | omega
theorem dshl_spec (d a k : Wd) (ha : ¬ TS a) (hk : ¬ TS k) (st : St)
    (hlen : st.w 20 + st.w k + W ≤ st.dirty.length)
    (hlt : st.dirty.length < 2 ^ W) :
    Fw x W S (dshl d a k) st (fun st' => MPost W TS d ((st.w a <<< st.w k) % 2 ^ W) st st' ∧
      st'.da = st.w 20) (16 * opCost W S) := by
  unfold TS at ha hk
  refine ⟨_, _, run_seqs (x := x) (W := W) (S := S) (os := [.add 62 20 k, .setDA 62,
      .loadD 61, .setDA 20, .loadD 60, .zero 63, .storeD 63, .setDA 62, .storeD a,
      .setDA 20, .loadD 63, .setDA 62, .storeD 61, .setDA 20, .storeD 60, .copy d 63])
      rfl (by simp) st, ?_, le_rfl⟩
  have hm : (st.w 20 + st.w k) % 2 ^ W = st.w 20 + st.w k := Nat.mod_eq_of_lt (by omega)
  have ha1 : a ≠ 60 := ne_of_val (by omega)
  have ha2 : a ≠ 61 := ne_of_val (by omega)
  have ha3 : a ≠ 62 := ne_of_val (by omega)
  have ha4 : a ≠ 63 := ne_of_val (by omega)
  simp [MPost, applyAll_cons, applyAll_nil, Op.apply, hm, ha1, ha2, ha3, ha4, shl_restore]
  refine ⟨shl_tape _ _ _ _ (by omega), ?_, ?_⟩
  · intro i hi hi'
    unfold TS at hi'
    have e1 : i ≠ 60 := ne_of_val (by omega)
    have e2 : i ≠ 61 := ne_of_val (by omega)
    have e3 : i ≠ 62 := ne_of_val (by omega)
    have e4 : i ≠ 63 := ne_of_val (by omega)
    simp [hi, e1, e2, e3, e4]
  · intro i hi
    unfold TS at hi
    have h4 : i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by
      rcases i with ⟨v, hv⟩
      simp only [Fin.ext_iff, Fin.val_ofNat] at hi ⊢
      omega
    rcases h4 with rfl | rfl | rfl | rfl <;> simp only [reduceCtorEq, Fin.reduceEq, if_false, if_true] <;> (try split_ifs) <;>
      first | exact rdBits_lt _ _ _ | exact Nat.zero_lt_two_pow _ | omega
theorem mulB_step (W D H T : ℕ) (hT : 0 < T) (hM : D + H * T < 2 ^ W) :
    (if T % 2 = 1 then (D + H) % 2 ^ W else D) + (H + H) % 2 ^ W * (T / 2) = D + H * T ∧
    (if T % 2 = 1 then (D + H) % 2 ^ W else D) ≤ D + H * T := by
  rcases Nat.even_or_odd' T with ⟨q, rfl | rfl⟩
  · have hq : 0 < q := by omega
    have h2 : H + H ≤ H * (2 * q) := by nlinarith
    rw [show 2 * q % 2 = 0 by omega, if_neg (by omega), Nat.mod_eq_of_lt (by omega),
      show 2 * q / 2 = q by omega]
    constructor
    · ring
    · omega
  · rw [show (2 * q + 1) % 2 = 1 by omega, if_pos rfl, show (2 * q + 1) / 2 = q by omega]
    have h1 : D + H ≤ D + H * (2 * q + 1) := by nlinarith
    rw [Nat.mod_eq_of_lt (by omega)]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have h2 : H + H ≤ H * (2 * q + 1) := by nlinarith
      rw [Nat.mod_eq_of_lt (by omega)]
      constructor
      · ring
      · omega
theorem size_half_lt {n : ℕ} (h : n ≠ 0) : Nat.size (n / 2) < Nat.size n := by
  rw [Nat.lt_size]
  rcases Nat.eq_zero_or_pos (Nat.size (n / 2)) with h0 | hp
  · rw [h0]; omega
  · have h1 : 2 ^ (Nat.size (n / 2) - 1) ≤ n / 2 := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ Nat.size (n / 2) = 2 * 2 ^ (Nat.size (n / 2) - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
theorem mulB_spec (d a c : Wd) (hd : ¬ TM d) (ha : a ≠ 56) (st : St)
    (hA : st.w a < 2 ^ W) (hC : st.w c < 2 ^ W) (hAC : st.w a * st.w c < 2 ^ W) :
    Fw x W S (mulB d a c) st (fun st' => MPost W TM d (st.w a * st.w c) st st' ∧
      st'.da = st.da) ((Nat.size (st.w c) + 2) * (8 * opCost W S)) := by
  unfold TM at hd
  have hd55 : d ≠ 55 := ne_of_val (by omega)
  have hd56 : d ≠ 56 := ne_of_val (by omega)
  have hd57 : d ≠ 57 := ne_of_val (by omega)
  have hW1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  set A := st.w a
  set C := st.w c
  have hctl : ctlCost ≤ opCost W S := by unfold ctlCost opCost; omega
  have hsz : Nat.size ((applyAll x W [.copy 56 c, .copy 57 a, .zero d, .nez 55 56] st).w 56) =
      Nat.size C := by
    simp [applyAll_cons, Op.apply, show (56 : Wd) ≠ 57 by decide, Ne.symm hd56, C]
  refine fw_mono (c := 4 * opCost W S + (Nat.size C + 1) * ((opCost W S + ctlCost +
    3 * opCost W S) + ctlCost)) ?_ (fun _ h => h) (by nlinarith)
  rw [← hsz]
  refine fw_seq (fw_ops [.copy 56 c, .copy 57 a, .zero d, .nez 55 56] rfl (by simp) st) ?_
  rintro s1 rfl
  let I : St → Prop := fun s => s.w d + s.w 57 * s.w 56 = A * C ∧
    s.w 55 = (if s.w 56 = 0 then 0 else 1) ∧ s.w 56 ≤ C ∧
    (∀ i : Wd, i ≠ d → ¬ (55 ≤ i.val ∧ i.val < 58) → s.w i = st.w i) ∧
    (∀ i : Wd, 55 ≤ i.val ∧ i.val < 58 → s.w i < 2 ^ W) ∧ s.w d < 2 ^ W ∧
    s.dirty = st.dirty ∧ s.stk = st.stk ∧ s.ia = st.ia ∧ s.da = st.da
  have hw : ∀ i, (applyAll x W [.copy 56 c, .copy 57 a, .zero d, .nez 55 56] st).w i =
      if i = 55 then (if C = 0 then 0 else 1) else if i = d then 0 else if i = 57 then A
      else if i = 56 then C else st.w i := by
    intro i
    simp only [applyAll_cons, applyAll_nil, Op.apply, set_w, if_neg ha, if_pos rfl,
      if_neg (Ne.symm hd56), show (57 : Wd) ≠ 56 by decide, show (56 : Wd) ≠ 57 by decide,
      if_false, if_true, A, C]
  have hI0 : I (applyAll x W [.copy 56 c, .copy 57 a, .zero d, .nez 55 56] st) := by
    have hd' : (applyAll x W [.copy 56 c, .copy 57 a, .zero d, .nez 55 56] st).dirty = st.dirty ∧
        (applyAll x W [.copy 56 c, .copy 57 a, .zero d, .nez 55 56] st).stk = st.stk ∧
        (applyAll x W [.copy 56 c, .copy 57 a, .zero d, .nez 55 56] st).ia = st.ia ∧
        (applyAll x W [.copy 56 c, .copy 57 a, .zero d, .nez 55 56] st).da = st.da := by
      simp [applyAll_cons, Op.apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hd'.1, hd'.2.1, hd'.2.2.1, hd'.2.2.2⟩
    · rw [hw d, hw 57, hw 56]
      simp [hd55, Ne.symm hd57, Ne.symm hd56, mul_comm]
    · rw [hw 55, hw 56]; simp [Ne.symm hd56]
    · rw [hw 56]; simp [Ne.symm hd56]
    · intro i hi hi'
      have e1 : i ≠ 55 := ne_of_val (by omega)
      have e2 : i ≠ 56 := ne_of_val (by omega)
      have e3 : i ≠ 57 := ne_of_val (by omega)
      rw [hw i]; simp [e1, e2, e3, hi]
    · intro i hi
      have h3 : i = 55 ∨ i = 56 ∨ i = 57 := by
        rcases i with ⟨v, hv⟩
        simp only [Fin.ext_iff] at hi ⊢
        omega
      rcases h3 with rfl | rfl | rfl <;> rw [hw] <;> simp [Ne.symm hd55, Ne.symm hd56,
        Ne.symm hd57] <;> (try split_ifs) <;> first | omega | exact hC | exact hA
    · rw [hw d]; simp [hd55]
  refine fw_mono (fw_loop (k := 55) I (fun s => Nat.size (s.w 56)) _ hI0 ?_) ?_ le_rfl
  · intro s hs hodd
    obtain ⟨h1, h55, hle, hfr, htb, hdb, hdi, hsk, hia, hda⟩ := hs
    have hT : s.w 56 ≠ 0 := by intro h0; rw [h0] at h55; simp at h55; omega
    have hM : s.w d + s.w 57 * s.w 56 < 2 ^ W := by rw [h1]; exact hAC
    obtain ⟨hstep, hstep2⟩ := mulB_step W (s.w d) (s.w 57) (s.w 56) (by omega) hM
    refine fw_seq (Q1 := fun s2 => s2 = s.set d (if s.w 56 % 2 = 1 then (s.w d + s.w 57) % 2 ^ W
      else s.w d)) ?_ ?_
    · refine fw_mono (fw_ite (k := 56) (Q := fun s2 => s2 = s.set d (if s.w 56 % 2 = 1 then
        (s.w d + s.w 57) % 2 ^ W else s.w d))
        (fun h => fw_op (.add d d 57) rfl (by simp [Op.apply, h]))
        (fun h => fw_op (.copy 57 57) rfl ?_)) (fun _ h => h) le_rfl
      simp only [Op.apply, h, show ¬ (0 = 1) by omega, if_false]
      cases s
      simp only [St.set]
      congr 1
      funext i
      simp [Function.update_apply]
      split_ifs with h1 h2 <;> subst_vars <;> rfl
    · rintro s2 rfl
      refine fw_mono (fw_ops [.add 57 57 57, .shr 56 56, .nez 55 56] rfl (by simp) _) ?_
        (by simp only [List.length_cons, List.length_nil]; omega)
      rintro s3 rfl
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp only [applyAll_cons, applyAll_nil, Op.apply, set_w, set_dirty, set_stk, set_ia,
        set_da, if_pos rfl, if_neg hd56, if_neg hd57, if_neg hd55, Ne.symm hd56, Ne.symm hd57,
        Ne.symm hd55, if_false, show (56 : Wd) ≠ 57 by decide, show (55 : Wd) ≠ 57 by decide,
        show (55 : Wd) ≠ 56 by decide, show (56 : Wd) ≠ 55 by decide,
        show (57 : Wd) ≠ 56 by decide, show (57 : Wd) ≠ 55 by decide, if_true, ite_true]
      · rw [← h1]; exact hstep
      · exact le_trans (Nat.div_le_self _ _) hle
      · intro i hi hi'
        have e1 : i ≠ 55 := ne_of_val (by omega)
        have e2 : i ≠ 56 := ne_of_val (by omega)
        have e3 : i ≠ 57 := ne_of_val (by omega)
        simp [e1, e2, e3, hi]
        exact hfr i hi hi'
      · intro i hi
        have h3 : i = 55 ∨ i = 56 ∨ i = 57 := by
          rcases i with ⟨v, hv⟩
          simp only [Fin.ext_iff] at hi ⊢
          omega
        have h56 : s.w 56 < 2 ^ W := htb 56 (by decide)
        rcases h3 with rfl | rfl | rfl <;> simp <;> (try split_ifs) <;>
          first | omega | exact Nat.mod_lt _ (by omega) | exact lt_of_le_of_lt (Nat.div_le_self _ _) h56
      · split_ifs
        · exact Nat.mod_lt _ (by omega)
        · exact hdb
      · exact hdi
      · exact hsk
      · exact hia
      · exact hda
      · exact size_half_lt hT
  · rintro s ⟨⟨h1, h55, hle, hfr, htb, hdb, hdi, hsk, hia, hda⟩, h0⟩
    have hT : s.w 56 = 0 := by
      by_contra hne; rw [h55, if_neg hne] at h0; simp at h0
    refine ⟨⟨?_, hfr, htb, hdi, hsk, hia⟩, hda⟩
    rw [hT, mul_zero, add_zero] at h1; exact h1
end
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CS494S.EV CS494S.EVA
abbrev opsP (l : List Op) : Prog := seqs (l.map Prog.op)
def Fr (D : Wd → Prop) (st s : St) : Prop :=
  (∀ i, ¬ D i → s.w i = st.w i) ∧ s.dirty = st.dirty ∧ s.stk = st.stk
theorem Fr.refl (D : Wd → Prop) (st : St) : Fr D st st := ⟨fun _ _ => rfl, rfl, rfl⟩
theorem Fr.trans {D : Wd → Prop} {a b c : St} (h1 : Fr D a b) (h2 : Fr D b c) : Fr D a c :=
  ⟨fun i hi => (h2.1 i hi).trans (h1.1 i hi), h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
theorem Fr.mono {D D' : Wd → Prop} {a b : St} (h : Fr D a b) (hm : ∀ i, D i → D' i) :
    Fr D' a b := ⟨fun i hi => h.1 i (fun h' => hi (hm i h')), h.2⟩
theorem Fr.w {D : Wd → Prop} {a b : St} (h : Fr D a b) (i : Wd) (hi : ¬ D i) : b.w i = a.w i :=
  h.1 i hi
def OkOp (D : Wd → Prop) : Op → Prop
  | .zero d | .inc d | .dec d | .add d _ _ | .sub d _ _ | .copy d _ | .shl d _ | .shr d _
  | .band d _ _ | .bor d _ _ | .bxor d _ _ | .lt d _ _ | .eqz d _ | .nez d _ | .getIA d
  | .getDA d | .readIn d | .readD d | .loadIn d | .loadD d => D d
  | .setDA _ => True
  | .incDA => True
  | .setIA _ => True
  | .incIA => True
  | _ => False
section
variable {x : List Bool} {W S : ℕ}
theorem fr_op (D : Wd → Prop) (o : Op) (h : OkOp D o) (st : St) :
    Fr D st (o.apply x W st) := by
  cases o <;> simp only [OkOp] at h
  all_goals first
    | exact False.elim h
    | (refine ⟨fun i hi => ?_, rfl, rfl⟩
       simp only [Op.apply, set_w]
       exact if_neg (fun (e : i = _) => hi (e ▸ h)))
    | exact ⟨fun i _ => rfl, rfl, rfl⟩
theorem fr_ops (D : Wd → Prop) (l : List Op) (h : ∀ o ∈ l, OkOp D o) (st : St) :
    Fr D st (applyAll x W l st) := by
  induction l generalizing st with
  | nil => exact Fr.refl D st
  | cons o l ih =>
    simp only [applyAll_cons]
    exact (fr_op D o (h o (by simp)) st).trans (ih (fun o' ho' => h o' (by simp [ho'])) _)
theorem applyAll_app (l1 l2 : List Op) (st : St) :
    applyAll x W (l1 ++ l2) st = applyAll x W l2 (applyAll x W l1 st) := by
  induction l1 generalizing st with
  | nil => rfl
  | cons o l ih => simp only [List.cons_append, applyAll_cons]; exact ih _
def ldcL (d : Wd) (k : ℕ) : List Op := .zero d :: List.replicate k (.inc d)
theorem applyAll_incs (d : Wd) (k : ℕ) (st : St) (h : st.w d + k < 2 ^ W) :
    applyAll x W (List.replicate k (.inc d)) st = st.set d (st.w d + k) := by
  induction k generalizing st with
  | zero =>
    cases st; simp only [List.replicate_zero, applyAll_nil, add_zero, St.set]
    congr 1; funext i; simp [Function.update_apply]; intro h; subst h; rfl
  | succ k ih =>
    rw [List.replicate_succ, applyAll_cons]
    simp only [Op.apply]
    rw [Nat.mod_eq_of_lt (by omega), ih _ (by simp; omega)]
    cases st; simp only [St.set, set_w, if_pos rfl]
    congr 1; funext i; simp [Function.update_apply]; split_ifs <;> omega
theorem applyAll_ldc (d : Wd) (k : ℕ) (st : St) (h : k < 2 ^ W) :
    applyAll x W (ldcL d k) st = st.set d k := by
  simp only [ldcL, applyAll_cons, Op.apply]
  rw [applyAll_incs _ _ _ (by simp; omega)]
  cases st; simp only [St.set, set_w, if_pos rfl, zero_add]
  congr 1; funext i; simp [Function.update_apply]; split_ifs <;> rfl
theorem ldcL_length (d : Wd) (k : ℕ) : (ldcL d k).length = k + 1 := by simp [ldcL]
theorem ldcL_noStk (d : Wd) (k : ℕ) : (ldcL d k).all (fun o => !isStk o) = true := by
  simp [ldcL, isStk]
theorem ldcL_ok (D : Wd → Prop) (d : Wd) (hd : D d) (k : ℕ) : ∀ o ∈ ldcL d k, OkOp D o := by
  intro o ho
  simp only [ldcL, List.mem_cons, List.mem_replicate] at ho
  rcases ho with rfl | ⟨_, rfl⟩ <;> exact hd
def disp (c t : Wd) : List Prog → Prog → Prog
  | [], d => d
  | p :: ps, d => .seq (.op (.eqz t c)) (.ite t p (.seq (.op (.dec c)) (disp c t ps d)))
theorem disp_fw (c t : Wd) (hct : t ≠ c) (D : Wd → Prop) (hc : D c) (ht : D t) (st0 : St)
    (Q : St → Prop) (cb : ℕ) (dflt : Prog) :
    ∀ (ps : List Prog) (v : ℕ) (s : St), Fr D st0 s → s.w c = v → v < 2 ^ W →
    (∀ k (hk : k < ps.length), v = k → ∀ s', Fr D st0 s' → Fw x W S ps[k] s' Q cb) →
    (ps.length ≤ v → ∀ s', Fr D st0 s' → Fw x W S dflt s' Q cb) →
    Fw x W S (disp c t ps dflt) s Q (cb + ps.length * (2 * opCost W S + ctlCost)) := by
  intro ps
  induction ps with
  | nil =>
    intro v s hs _ _ _ hd
    simpa [disp] using hd (by simp) s hs
  | cons p ps ih =>
    intro v s hs hv hW hb hd
    simp only [disp]
    have e : cb + (p :: ps).length * (2 * opCost W S + ctlCost) =
        opCost W S + ((cb + ps.length * (2 * opCost W S + ctlCost) + opCost W S) + ctlCost) := by
      simp only [List.length_cons]; ring
    rw [e]
    refine fw_seq (fw_op' (.eqz t c) rfl s) ?_
    rintro s1 rfl
    have hs1 : Fr D st0 (Op.apply x W s (.eqz t c)) := hs.trans (fr_op D (.eqz t c) ht s)
    refine fw_ite (fun h1 => ?_) (fun h0 => ?_)
    · have hv0 : v = 0 := by
        by_contra hne
        simp [Op.apply, set_w, hv, hne] at h1
      refine fw_mono (hb 0 (by simp) hv0 _ hs1) (fun _ h => h) (by omega)
    · have hv0 : v ≠ 0 := by
        intro h; simp [Op.apply, set_w, hv, h] at h0
      have e2 : cb + ps.length * (2 * opCost W S + ctlCost) + opCost W S =
          opCost W S + (cb + ps.length * (2 * opCost W S + ctlCost)) := by ring
      rw [e2]
      refine fw_seq (fw_op' (.dec c) rfl _) ?_
      rintro s2 rfl
      refine ih (v - 1) _ (hs1.trans (fr_op D (.dec c) hc _)) ?_ (by omega) ?_ ?_
      · simp only [Op.apply, set_w, if_pos rfl, if_neg (Ne.symm hct)]
        rw [hv]; exact dec_mod (by omega) hW
      · intro k hk hk' s' hs'
        have := hb (k + 1) (by simp; omega) (by omega) s' hs'
        simpa using this
      · intro hl s' hs'
        exact hd (by simp; omega) s' hs'
end
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
section
variable {x : List Bool} {W S : ℕ}
theorem dshr_fr (d a k : Wd) (ha : ¬ TS a) (hk : ¬ TS k) (st : St)
    (hA : st.w a < 2 ^ W) (hlen : st.w 20 + st.w k + W ≤ st.dirty.length)
    (hlt : st.dirty.length < 2 ^ W) :
    Fw x W S (dshr d a k) st (fun s => Fr (fun i => i = d ∨ TS i) st s ∧
      s.w d = st.w a / 2 ^ st.w k ∧ s.da = st.w 20) (16 * opCost W S) := by
  refine fw_mono (dshr_spec x W S d a k ha hk st hA hlen hlt) ?_ le_rfl
  rintro s ⟨⟨h1, h2, _, h4, h5, _⟩, h7⟩
  refine ⟨⟨fun i hi => ?_, h4, h5⟩, by rw [h1, Nat.shiftRight_eq_div_pow], h7⟩
  simp only [not_or] at hi
  exact h2 i hi.1 hi.2
theorem dshl_fr (d a k : Wd) (ha : ¬ TS a) (hk : ¬ TS k) (st : St)
    (hlen : st.w 20 + st.w k + W ≤ st.dirty.length)
    (hlt : st.dirty.length < 2 ^ W) (hM : st.w a * 2 ^ st.w k < 2 ^ W) :
    Fw x W S (dshl d a k) st (fun s => Fr (fun i => i = d ∨ TS i) st s ∧
      s.w d = st.w a * 2 ^ st.w k ∧ s.da = st.w 20) (16 * opCost W S) := by
  refine fw_mono (dshl_spec x W S d a k ha hk st hlen hlt) ?_ le_rfl
  rintro s ⟨⟨h1, h2, _, h4, h5, _⟩, h7⟩
  refine ⟨⟨fun i hi => ?_, h4, h5⟩, by rw [h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hM], h7⟩
  simp only [not_or] at hi
  exact h2 i hi.1 hi.2
theorem mulB_fr (d a c : Wd) (hd : ¬ TM d) (ha : a ≠ 56) (st : St)
    (hA : st.w a < 2 ^ W) (hC : st.w c < 2 ^ W) (hAC : st.w a * st.w c < 2 ^ W) :
    Fw x W S (mulB d a c) st (fun s => Fr (fun i => i = d ∨ TM i) st s ∧
      s.w d = st.w a * st.w c ∧ s.da = st.da) ((Nat.size (st.w c) + 2) * (8 * opCost W S)) := by
  refine fw_mono (mulB_spec x W S d a c hd ha st hA hC hAC) ?_ le_rfl
  rintro s ⟨⟨h1, h2, _, h4, h5, _⟩, h7⟩
  refine ⟨⟨fun i hi => ?_, h4, h5⟩, h1, h7⟩
  simp only [not_or] at hi
  exact h2 i hi.1 hi.2
theorem ops_fr (D : Wd → Prop) (l : List Op) (hl : ∀ o ∈ l, OkOp D o)
    (hs : l.all (fun o => !isStk o) = true) (hne : l ≠ []) (st : St) :
    Fw x W S (opsP l) st (fun s => s = applyAll x W l st ∧ Fr D st s) (l.length * opCost W S) :=
  fw_mono (fw_ops l hs hne st) (fun s hs' => ⟨hs', hs' ▸ fr_ops D l hl st⟩) le_rfl
end
def DecW (i : Wd) : Prop := (49 ≤ i.val ∧ i.val ≤ 54) ∨ i = 58 ∨ TS i
def decP : Prog := seqs [
  opsP [.copy 49 13, .dec 49, .band 49 41 49],
  dshr 50 41 10,
  opsP [.copy 51 11, .dec 51, .band 52 50 51],
  dshr 50 50 8,
  opsP [.band 53 50 51],
  dshr 50 50 8,
  opsP [.shr 54 50, .shr 54 54, .shr 54 54, .shr 54 54, .shr 54 54,
    .shl 58 54, .shl 58 58, .shl 58 58, .shl 58 58, .shl 58 58, .sub 50 50 58]]
theorem and_pow_sub_one (a k : ℕ) : a &&& (2 ^ k - 1) = a % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod a k
theorem decP_fw {x : List Bool} {S n b : ℕ} (st : St) (hI : InvC n b st)
    (hi : st.w 41 < (prmOf n b).sz) :
    Fw x (Wof n b) S decP st (fun s => Fr DecW st s ∧ s.da = baseOf n b ∧
      s.w 49 = (prmOf n b).xOf (st.w 41) ∧ s.w 50 = (prmOf n b).kOf (st.w 41) ∧
      s.w 52 = (prmOf n b).bOf (st.w 41) ∧ s.w 53 = (prmOf n b).aOf (st.w 41) ∧
      s.w 54 = (prmOf n b).GOf (st.w 41)) (80 * opCost (Wof n b) S) := by
  obtain ⟨hok, hcap, hroom, hszc, hhpc, -⟩ := hI.bnds
  have hlen : st.dirty.length = capC n b := hI.dlen
  have h20 : st.w 20 = baseOf n b := hI.w20
  set p := prmOf n b with hp
  set W := Wof n b with hW
  have hsz : p.sz = 2 ^ p.LS := Prm.sz_eq p hok.c0_le
  have hLS : p.LS = p.lN + p.c0 + 5 + p.lx := rfl
  have hX : p.X = 2 ^ p.lx := rfl
  have hg : p.g = 2 ^ p.c0 := rfl
  have hXle : p.X ≤ p.sz := by
    rw [hX, hsz]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hszW : p.sz < 2 ^ W := by omega
  have hlx : p.lx < W := by
    by_contra hc
    have : 2 ^ W ≤ p.X := by rw [hX]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc0 : p.c0 < W := by
    have := hok.eMax_le; unfold Prm.eMax at this; have : p.W = W := rfl; omega
  set i := st.w 41 with hi_def
  have hiW : i < 2 ^ W := by omega
  have hX1 : 1 ≤ p.X := Nat.one_le_two_pow
  have hg1 : 1 ≤ p.g := Nat.one_le_two_pow
  have hgW : p.g < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hc0
  have hXW : p.X < 2 ^ W := by omega
  have e1 : 80 * opCost W S = 3 * opCost W S + (16 * opCost W S + (3 * opCost W S +
      (16 * opCost W S + (1 * opCost W S + (16 * opCost W S + 25 * opCost W S))))) := by ring
  rw [e1]
  refine fw_seq (ops_fr DecW [.copy 49 13, .dec 49, .band 49 41 49]
    (by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> simp [OkOp, DecW])
    rfl (by simp) st) ?_
  rintro s1 ⟨rfl, hf1⟩
  have v1 : (applyAll x W [.copy 49 13, .dec 49, .band 49 41 49] st).w 49 = p.xOf i := by
    simp [applyAll_cons, Op.apply, hI.w13]
    rw [dec_mod hX1 hXW, hX, and_pow_sub_one]; rfl
  set s1 := applyAll x W [.copy 49 13, .dec 49, .band 49 41 49] st with hs1
  have hs1w : ∀ j : Wd, ¬ DecW j → s1.w j = st.w j := hf1.1
  refine fw_seq (dshr_fr 50 41 10 (by simp [TS]) (by simp [TS]) s1
    (by rw [hs1w 41 (by simp [DecW, TS])]; exact hiW)
    (by rw [hs1w 20 (by simp [DecW, TS]), hs1w 10 (by simp [DecW, TS]), hf1.2.1, hlen, h20,
      hI.w10]; have : p.lx = lxof n b := rfl; omega)
    (by rw [hf1.2.1, hlen]; exact hcap)) ?_
  rintro s2 ⟨hf2, v2, hda2⟩
  rw [hs1w 41 (by simp [DecW, TS]), hs1w 10 (by simp [DecW, TS]), hI.w10] at v2
  have hlx' : lxof n b = p.lx := rfl
  rw [hlx', ← hX] at v2
  have hf2' : Fr DecW st s2 := hf1.trans (hf2.mono (fun j hj => by
    rcases hj with rfl | h <;> simp_all [DecW]))
  have c2 : ∀ j : Wd, ¬ (j = 50 ∨ TS j) → s2.w j = s1.w j := hf2.1
  have u2 : ∀ j : Wd, ¬ DecW j → s2.w j = st.w j := hf2'.1
  have v21 : s2.w 49 = p.xOf i := by rw [c2 49 (by simp [TS]), v1]
  refine fw_seq (ops_fr DecW [.copy 51 11, .dec 51, .band 52 50 51]
    (by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> simp [OkOp, DecW])
    rfl (by simp) s2) ?_
  rintro s3 ⟨rfl, hf3⟩
  have g11 : s2.w 11 = p.g := by rw [u2 11 (by simp [DecW, TS]), hI.w11]
  have v3b : (applyAll x W [.copy 51 11, .dec 51, .band 52 50 51] s2).w 52 = p.bOf i := by
    simp [applyAll_cons, Op.apply, g11]
    rw [dec_mod hg1 hgW, v2, hg, and_pow_sub_one, ← hg]; rfl
  have v3g : (applyAll x W [.copy 51 11, .dec 51, .band 52 50 51] s2).w 51 = p.g - 1 := by
    simp [applyAll_cons, Op.apply, g11]
    rw [dec_mod hg1 hgW]
  set s3 := applyAll x W [.copy 51 11, .dec 51, .band 52 50 51] s2 with hs3
  have c3 : ∀ j : Wd, ¬ DecW j → s3.w j = s2.w j := hf3.1
  have hf3' : Fr DecW st s3 := hf2'.trans hf3
  have u3 : ∀ j : Wd, ¬ DecW j → s3.w j = st.w j := hf3'.1
  have v350 : s3.w 50 = i / p.X := by
    rw [hs3]; simp [applyAll_cons, Op.apply]; exact v2
  have v349 : s3.w 49 = p.xOf i := by
    rw [hs3]; simp [applyAll_cons, Op.apply]; exact v21
  have hda3 : s3.da = baseOf n b := by rw [hs3]; simp [applyAll_cons, Op.apply]; rw [hda2]; exact h20
  have hlen3 : s3.dirty.length = capC n b := by rw [hf3'.2.1, hlen]
  have h20' : s3.w 20 = baseOf n b := by rw [u3 20 (by simp [DecW, TS]), h20]
  have h8' : s3.w 8 = p.c0 := by rw [u3 8 (by simp [DecW, TS]), hI.w8]; rfl
  refine fw_seq (dshr_fr 50 50 8 (by simp [TS]) (by simp [TS]) s3
    (by rw [v350]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hiW)
    (by rw [h20', h8', hlen3]; omega) (by rw [hlen3]; exact hcap)) ?_
  rintro s4 ⟨hf4, v4, hda4⟩
  rw [v350, h8', ← hg] at v4
  have c4 : ∀ j : Wd, ¬ (j = 50 ∨ TS j) → s4.w j = s3.w j := hf4.1
  have hf4' : Fr DecW st s4 := hf3'.trans (hf4.mono (fun j hj => by
    rcases hj with rfl | h <;> simp_all [DecW]))
  refine fw_seq (ops_fr DecW [.band 53 50 51]
    (by intro o ho; simp at ho; rcases ho with rfl <;> simp [OkOp, DecW])
    rfl (by simp) s4) ?_
  rintro s5 ⟨rfl, hf5⟩
  have g51 : s4.w 51 = p.g - 1 := by rw [c4 51 (by simp [TS]), v3g]
  have v5a : (applyAll x W [.band 53 50 51] s4).w 53 = p.aOf i := by
    simp [applyAll_cons, Op.apply, g51, v4]
    rw [hg, and_pow_sub_one, ← hg]; rfl
  set s5 := applyAll x W [.band 53 50 51] s4 with hs5
  have hf5' : Fr DecW st s5 := hf4'.trans hf5
  have u5 : ∀ j : Wd, ¬ DecW j → s5.w j = st.w j := hf5'.1
  have v550 : s5.w 50 = i / p.X / p.g := by rw [hs5]; simp [applyAll_cons, Op.apply]; exact v4
  have hlen5 : s5.dirty.length = capC n b := by rw [hf5'.2.1, hlen]
  have h20'' : s5.w 20 = baseOf n b := by rw [u5 20 (by simp [DecW, TS]), h20]
  have h8'' : s5.w 8 = p.c0 := by rw [u5 8 (by simp [DecW, TS]), hI.w8]; rfl
  refine fw_seq (dshr_fr 50 50 8 (by simp [TS]) (by simp [TS]) s5
    (by rw [v550]; exact lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hiW)
    (by rw [h20'', h8'', hlen5]; omega) (by rw [hlen5]; exact hcap)) ?_
  rintro s6 ⟨hf6, v6, hda6⟩
  rw [v550, h8'', ← hg] at v6
  have c6 : ∀ j : Wd, ¬ (j = 50 ∨ TS j) → s6.w j = s5.w j := hf6.1
  have hf6' : Fr DecW st s6 := hf5'.trans (hf6.mono (fun j hj => by
    rcases hj with rfl | h <;> simp_all [DecW]))
  refine fw_mono (ops_fr DecW [.shr 54 50, .shr 54 54, .shr 54 54, .shr 54 54, .shr 54 54,
    .shl 58 54, .shl 58 58, .shl 58 58, .shl 58 58, .shl 58 58, .sub 50 50 58]
    (by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp [OkOp, DecW])
    rfl (by simp) s6) ?_ (by simp only [List.length_cons, List.length_nil]; omega)
  rintro s7 ⟨rfl, hf7⟩
  set Y := i / p.X / p.g / p.g with hY
  have hYW : Y < 2 ^ W := lt_of_le_of_lt (by
    rw [hY]; exact le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _)
      (Nat.div_le_self _ _))) hiW
  have hY32 : Y / 2 / 2 / 2 / 2 / 2 = Y / 32 := by simp [Nat.div_div_eq_div_mul]
  have hm : ∀ k ≤ 32, Y / 32 * k < 2 ^ W := fun k hk =>
    lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hk) (Nat.div_mul_le_self Y 32)) hYW
  have hsub : Y / 32 * 32 ≤ Y := Nat.div_mul_le_self Y 32
  refine ⟨hf6'.trans hf7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [applyAll_cons, Op.apply]; rw [hda6, h20'']
  · simp [applyAll_cons, Op.apply]; rw [c6 49 (by simp [TS]), hs5]
    simp [applyAll_cons, Op.apply]; rw [c4 49 (by simp [TS]), v349]
  · simp [applyAll_cons, Op.apply, v6]
    rw [hY32, show 2 * (2 * (2 * (2 * (2 * (Y / 32))))) = Y / 32 * 32 by ring,
      Nat.mod_eq_of_lt (hm 32 le_rfl), sub_mod_eq hsub hYW]
    have := Nat.div_add_mod Y 32
    show _ = Y % 32
    omega
  · simp [applyAll_cons, Op.apply]; rw [c6 52 (by simp [TS]), hs5]
    simp [applyAll_cons, Op.apply]; rw [c4 52 (by simp [TS]), v3b]
  · simp [applyAll_cons, Op.apply]; rw [c6 53 (by simp [TS]), v5a]
  · simp [applyAll_cons, Op.apply, v6]
    rw [hY32]; rfl
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def ScD (i : Wd) : Prop := 43 ≤ i.val ∧ i.val < 64 ∧ i ≠ 59
def zds : List Wd := [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
def zl : List Op := .setDA 59 :: zds.map Op.zero
def wrapD (body : Prog) : Prog := .seq (.op (.getDA 59)) (.seq body (opsP zl))
section
variable {x : List Bool} {W S : ℕ}
theorem zs_w (ds : List Wd) (s : St) (i : Wd) :
    (applyAll x W (ds.map Op.zero) s).w i = if i ∈ ds then 0 else s.w i := by
  induction ds generalizing s with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, applyAll_cons, ih, Op.apply, set_w, List.mem_cons]
    by_cases h1 : i ∈ ds
    · simp [h1]
    · by_cases h2 : i = d <;> simp [h1, h2]
theorem mem_zds (i : Wd) : i ∈ zds ↔ 49 ≤ i.val ∧ i.val < 64 := by
  revert i; decide
theorem zl_w (s : St) (i : Wd) :
    (applyAll x W zl s).w i = if 49 ≤ i.val ∧ i.val < 64 then 0 else s.w i := by
  simp only [zl, applyAll_cons, zs_w, mem_zds]
  rfl
theorem zs_other (ds : List Wd) (s : St) :
    (applyAll x W (ds.map Op.zero) s).da = s.da ∧ (applyAll x W (ds.map Op.zero) s).dirty = s.dirty ∧
      (applyAll x W (ds.map Op.zero) s).stk = s.stk := by
  induction ds generalizing s with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, applyAll_cons]
    obtain ⟨a, b, c⟩ := ih (Op.apply x W s (.zero d))
    exact ⟨a.trans rfl, b.trans rfl, c.trans rfl⟩
theorem zl_da (s : St) : (applyAll x W zl s).da = s.w 59 := by
  simp only [zl, applyAll_cons, (zs_other _ _).1]; rfl
theorem zl_dirty (s : St) : (applyAll x W zl s).dirty = s.dirty := by
  simp only [zl, applyAll_cons, (zs_other _ _).2.1]; rfl
theorem zl_stk (s : St) : (applyAll x W zl s).stk = s.stk := by
  simp only [zl, applyAll_cons, (zs_other _ _).2.2]; rfl
theorem wrap_desc {Inv pre : St → Prop} {post : St → St → Prop} {body : Prog} {cb cD : ℕ}
    (hc : opCost W S + cb + 16 * opCost W S ≤ cD)
    (hpost : ∀ st s s', (∀ i : Wd, 43 ≤ i.val → i.val < 49 → s'.w i = s.w i) →
      post st s → post st s')
    (h : ∀ st, Inv st → pre st → (∀ i, st.w i < 2 ^ W) →
      Fw x W S body (st.set 59 st.da)
        (fun s => Fr ScD (st.set 59 st.da) s ∧ post st s ∧
          ∀ i : Wd, 43 ≤ i.val → i.val < 49 → s.w i < 2 ^ W) cb) :
    Desc x W S Inv (wrapD body) pre post cD := by
  intro st ⟨hI, hp, hb⟩
  have H : Fw x W S (wrapD body) st (fun s' => post st s' ∧
      (∀ i : Wd, (i.val < 43 ∨ 64 ≤ i.val) → s'.w i = st.w i) ∧
      s'.da = st.da ∧ s'.dirty = st.dirty ∧ s'.stk = st.stk ∧ ∀ i, s'.w i < 2 ^ W)
      (opCost W S + (cb + 16 * opCost W S)) := by
    refine fw_seq (fw_op' (.getDA 59) rfl st) ?_
    rintro s0 rfl
    have e0 : Op.apply x W st (.getDA 59) = st.set 59 st.da := rfl
    rw [e0]
    refine fw_seq (h st hI hp hb) ?_
    rintro s ⟨hf, hps, hbs⟩
    refine fw_mono (fw_ops zl rfl (by simp [zl]) s) ?_ (by simp [zl, zds])
    rintro s' rfl
    have h59 : s.w 59 = st.da := by
      rw [hf.1 59 (by simp [ScD])]; simp
    have hfr : ∀ i : Wd, (i.val < 43 ∨ 64 ≤ i.val) → s.w i = st.w i := by
      intro i hi
      rw [hf.1 i (by simp only [ScD]; omega)]
      have : i ≠ 59 := ne_of_val (by omega)
      simp [this]
    refine ⟨hpost st s _ (fun i h1 h2 => by rw [zl_w, if_neg (by omega)]) hps, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; rw [zl_w, if_neg (by omega)]; exact hfr i hi
    · rw [zl_da, h59]
    · rw [zl_dirty, hf.2.1]; rfl
    · rw [zl_stk, hf.2.2]; rfl
    · intro i
      rw [zl_w]
      split_ifs with h1
      · exact Nat.two_pow_pos W
      · rcases Nat.lt_or_ge i.val 43 with h2 | h2
        · rw [hfr i (Or.inl h2)]; exact hb i
        · rcases Nat.lt_or_ge i.val 49 with h3 | h3
          · exact hbs i h2 h3
          · rw [hfr i (Or.inr (by omega))]; exact hb i
  obtain ⟨s', c', hr, hq, hcc⟩ := H
  exact ⟨s', c', hr, hq, le_trans hcc (show _ ≤ cD by omega)⟩
end
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
theorem _root_.CS494S.InvC.set59 {n b : ℕ} {st : St} (h : InvC n b st) (v : ℕ) : InvC n b (st.set 59 v) :=
  InvC.stable n b st _ (fun i hi => by
    have : i ≠ 59 := ne_of_val (by omega)
    simp [this]) rfl h
theorem cDof_ge (n b : ℕ) : 10 ^ 5 * (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) *
    opCost (Wof n b) (Sof n) ≤ cDof n b := by
  unfold cDof
  have : 1 ≤ (Kof n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e : 10 ^ 5 * (Kof n + 1) ^ 2 * (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) *
      opCost (Wof n b) (Sof n) = (Kof n + 1) ^ 2 * (10 ^ 5 *
      (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) * opCost (Wof n b) (Sof n)) := by ring
  rw [e]
  exact Nat.le_mul_of_pos_left _ (by omega)
def dSizeP : Prog := wrapD (opsP [.copy 43 21])
theorem dSizeP_ok (x : List Bool) (n b : ℕ) :
    Desc x (Wof n b) (Sof n) (InvC n b) dSizeP (fun st => st.w 40 ≤ (prmOf n b).vc.depth)
      (fun st st' => st'.w 43 = (prmOf n b).vc.size (st.w 40)) (cDof n b) := by
  refine wrap_desc (cb := opCost (Wof n b) (Sof n)) ?_ ?_ ?_
  · refine le_trans ?_ (cDof_ge n b)
    have : 8 ≤ Nat.log 2 n + Nat.log 2 (Wof n b) + 8 := by omega
    nlinarith
  · intro st s s' h hs; rw [h 43 (by decide) (by decide)]; exact hs
  · intro st hI _ hb
    obtain ⟨hok, hcap, hroom, hszc, hhpc, -⟩ := hI.bnds
    refine fw_mono (ops_fr ScD [.copy 43 21] (by intro o ho; simp at ho; subst ho; simp [OkOp, ScD])
      rfl (by simp) _) ?_ (by simp)
    rintro s ⟨rfl, hf⟩
    have hsz : (prmOf n b).sz = 2 ^ (prmOf n b).LS := Prm.sz_eq _ hok.c0_le
    refine ⟨hf, ?_, ?_⟩
    · simp [applyAll_cons, Op.apply, hI.w21]; rfl
    · intro i h1 h2
      have h59 : i ≠ 59 := ne_of_val (by omega)
      by_cases h3 : i = 43
      · subst h3; simp [applyAll_cons, Op.apply, hI.w21]; omega
      · simp [applyAll_cons, Op.apply, h3, h59]; exact hb i
theorem band01 (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : ℕ) &&& (if q then 1 else 0 : ℕ)) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem size_le_of_lt {v e : ℕ} (h : v < 2 ^ e) : Nat.size v ≤ e := Nat.size_le.mpr h
theorem DecW_ScD : ∀ j : Wd, DecW j → ScD j := by unfold DecW TS ScD; decide
theorem TS_ScD : ∀ j : Wd, TS j → ScD j := by unfold TS ScD; decide
theorem TM_ScD : ∀ j : Wd, TM j → ScD j := by unfold TM ScD; decide
theorem ScD_of_lt : ∀ j : Wd, ¬ ScD j → j.val < 43 ∨ 64 ≤ j.val ∨ j = 59 := by unfold ScD; decide
def dOutB : Prog := seqs [decP,
  dshl 54 54 8,
  opsP [.add 54 54 53],
  mulB 44 2 54,
  mulB 45 49 5,
  opsP [.add 44 44 45,
    .eqz 43 50, .eqz 58 52, .band 43 43 58, .lt 58 49 34, .band 43 43 58,
    .lt 58 54 1, .band 43 43 58, .lt 58 45 2, .band 43 43 58, .lt 58 2 45],
  .ite 58 (opsP [.zero 46]) (opsP [.sub 46 2 45]),
  opsP [.lt 58 5 46],
  .ite 58 (opsP [.copy 46 5]) (opsP [.copy 46 46]),
  opsP [.zero 45]]
def dOutP : Prog := wrapD dOutB
theorem okops_ScD (l : List Op) (h : ∀ o ∈ l, OkOp ScD o) : ∀ o ∈ l, OkOp ScD o := h
theorem dOutB_fw {x : List Bool} {n b : ℕ} (st : St) (hI : InvC n b st)
    (hi : st.w 41 < (prmOf n b).sz) (hb : ∀ i, st.w i < 2 ^ Wof n b) :
    Fw x (Wof n b) (Sof n) dOutB (st.set 59 st.da) (fun s => Fr ScD (st.set 59 st.da) s ∧
      (s.w 43 = ((prmOf n b).om.act (st.w 41)).toNat ∧ s.w 44 = (prmOf n b).om.a (st.w 41) ∧
        s.w 45 = (prmOf n b).om.lo (st.w 41) ∧ s.w 46 = (prmOf n b).om.hi (st.w 41)) ∧
      ∀ i : Wd, 43 ≤ i.val → i.val < 49 → s.w i < 2 ^ Wof n b)
      ((8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 300) * opCost (Wof n b) (Sof n)) := by
  have hI0 := hI.set59 st.da
  obtain ⟨hok, hcap, hroom, hszc, hhpc, hwsz⟩ := hI.bnds
  have hlen : (st.set 59 st.da).dirty.length = capC n b := hI.dlen
  have e41 : (st.set 59 st.da).w 41 = st.w 41 := by simp
  set s0 := st.set 59 st.da with hs0
  set p := prmOf n b with hp
  set W := Wof n b with hW
  set S := Sof n with hS
  set i := st.w 41 with hi_def
  have hsz : p.sz = 2 ^ p.LS := Prm.sz_eq p hok.c0_le
  have hNeq : p.N = p.NGr * p.g := Prm.N_eq p hok.c0_le
  have hg : p.g = 2 ^ p.c0 := rfl
  have hc0 : p.c0 < W := by
    have := hok.eMax_le; unfold Prm.eMax at this; have : p.W = W := rfl; omega
  have hpW : p.W = W := rfl
  have hG := Prm.GOf_lt p i hi
  have ha := Prm.aOf_lt p i
  have hpos : p.pos i < p.N := Prm.pos_lt p _ _ hok.c0_le hG ha
  have hx := Prm.xOf_lt p i
  have hX1 : 1 ≤ p.X := Prm.X_pos p
  have hszN : p.N * p.X ≤ p.sz := by
    unfold Prm.sz; rw [hNeq]
    have := Prm.g_pos p
    have h1 : p.NGr * p.g * p.X ≤ p.NGr * p.g * p.X * (32 * p.g) :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc p.NGr * p.g * p.X ≤ p.NGr * p.g * p.X * (32 * p.g) := h1
      _ = p.NGr * (32 * p.g * p.g * p.X) := by ring
  have hbits := hok.bits
  have hPX := hok.P_le
  have hW4 := hok.W_ge
  have hbXW : b + 1 ≤ p.X * W := by
    have hpb : p.b = b := rfl
    have h1 : p.P * p.W ≤ p.X * p.W := Nat.mul_le_mul_right _ hPX
    rw [hpW] at h1 hbits; rw [hpb] at hbits
    omega
  have hAW : b * p.pos i + p.xOf i * W < p.N * p.X * W := by
    have h1 : b * p.pos i ≤ p.X * W * p.pos i := Nat.mul_le_mul_right _ (by omega)
    have h2 : p.xOf i * W < p.X * W := Nat.mul_lt_mul_of_pos_right hx (by omega)
    have h3 : p.X * W * (p.pos i + 1) ≤ p.X * W * p.N := Nat.mul_le_mul_left _ hpos
    nlinarith
  have hNXW : p.N * p.X * W < 2 ^ W := by
    have h1 : p.N * p.X * W ≤ W * p.sz := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hszN
    rw [hsz] at h1
    exact lt_of_le_of_lt (le_trans h1 hwsz) hcap
  have hXW1 : 1 ≤ p.X * W := Nat.mul_le_mul hX1 (show 1 ≤ W by omega)
  have hN1 : 1 ≤ p.N := by omega
  have hNle : p.N ≤ p.N * p.X * W := by
    calc p.N = p.N * 1 := (mul_one _).symm
      _ ≤ p.N * (p.X * W) := Nat.mul_le_mul_left _ hXW1
      _ = _ := by ring
  have hXWle : p.X * W ≤ p.N * p.X * W := by
    calc p.X * W = 1 * (p.X * W) := (one_mul _).symm
      _ ≤ p.N * (p.X * W) := Nat.mul_le_mul_right _ hN1
      _ = _ := by ring
  have hXle' : p.X ≤ p.X * W := Nat.le_mul_of_pos_right _ (by omega)
  have hposW : p.pos i < 2 ^ W := by omega
  have hbW : b < 2 ^ W := by omega
  have hxW : p.xOf i < 2 ^ W := by omega
  have hWW : W < 2 ^ W := Nat.lt_two_pow_self
  have hctl : ctlCost ≤ opCost W S := by unfold ctlCost opCost; omega
  refine fw_mono (c := 80 * opCost W S + (16 * opCost W S + (1 * opCost W S +
      ((p.lN + 2) * (8 * opCost W S) +
      ((Nat.log 2 W + 3) * (8 * opCost W S) + (11 * opCost W S + ((opCost W S + ctlCost) +
      (1 * opCost W S + ((opCost W S + ctlCost) + 1 * opCost W S))))))))) ?_ (fun _ h => h) ?_
  swap
  · have e : 80 * opCost W S + (16 * opCost W S + (1 * opCost W S +
      ((p.lN + 2) * (8 * opCost W S) +
      ((Nat.log 2 W + 3) * (8 * opCost W S) + (11 * opCost W S + ((opCost W S + ctlCost) +
      (1 * opCost W S + ((opCost W S + ctlCost) + 1 * opCost W S)))))))) =
      (8 * p.lN + 8 * Nat.log 2 W + 152) * opCost W S + 2 * ctlCost := by ring
    rw [e]
    have e2 : (8 * p.lN + 8 * Nat.log 2 W + 152) * opCost W S + 2 * opCost W S =
        (8 * p.lN + 8 * Nat.log 2 W + 154) * opCost W S := by ring
    have e3 : (8 * p.lN + 8 * Nat.log 2 W + 154) * opCost W S ≤
        (8 * p.lN + 8 * Nat.log 2 W + 300) * opCost W S := Nat.mul_le_mul_right _ (by omega)
    omega
  refine fw_seq (decP_fw s0 hI0 (by rw [e41]; exact hi)) ?_
  rintro s1 ⟨hf1, hda1, v49, v50, v52, v53, v54⟩
  rw [e41] at v49 v50 v52 v53 v54
  have hF1 : Fr ScD s0 s1 := hf1.mono DecW_ScD
  have u1 : ∀ j : Wd, ¬ ScD j → s1.w j = s0.w j := hF1.1
  have k1 : ∀ j : Wd, j.val < 43 → s1.w j = st.w j := fun j hj => by
    rw [u1 j (by simp [ScD]; omega)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have hlen1 : s1.dirty.length = capC n b := by rw [hF1.2.1, hlen]
  refine fw_seq (dshl_fr 54 54 8 (by simp [TS]) (by simp [TS]) s1
    (by rw [k1 20 (by decide), k1 8 (by decide), hI.w20, hI.w8, hlen1]
        have : c0of n = p.c0 := rfl
        omega)
    (by rw [hlen1]; exact hcap)
    (by rw [v54, k1 8 (by decide), hI.w8, show c0of n = p.c0 from rfl, ← hg]
        exact lt_of_le_of_lt (Nat.le_add_right _ _) hposW)) ?_
  rintro s2 ⟨hf2, v2, hda2⟩
  rw [v54, k1 8 (by decide), hI.w8, show c0of n = p.c0 from rfl, ← hg] at v2
  have c2 : ∀ j : Wd, ¬ (j = 54 ∨ TS j) → s2.w j = s1.w j := hf2.1
  have hF2 : Fr ScD s0 s2 := hF1.trans (hf2.mono (fun j hj => by
    rcases hj with rfl | h
    · unfold ScD; decide
    · exact TS_ScD j h))
  refine fw_seq (ops_fr ScD [.add 54 54 53] (by intro o ho; simp at ho; subst ho; simp [OkOp, ScD])
    rfl (by simp) s2) ?_
  rintro s3 ⟨rfl, hf3⟩
  have v3 : (applyAll x W [.add 54 54 53] s2).w 54 = p.pos i := by
    simp [applyAll_cons, Op.apply, v2, c2 53 (by simp [TS]), v53]
    exact Nat.mod_eq_of_lt hposW
  set s3 := applyAll x W [.add 54 54 53] s2 with hs3
  have c3 : ∀ j : Wd, j ≠ 54 → s3.w j = s2.w j := fun j hj => by
    rw [hs3]; simp [applyAll_cons, Op.apply, hj]
  have hF3 : Fr ScD s0 s3 := hF2.trans hf3
  have k3 : ∀ j : Wd, j.val < 43 → s3.w j = st.w j := fun j hj => by
    rw [hF3.1 j (by simp [ScD]; omega)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have e2 : s3.w 2 = b := by rw [k3 2 (by decide), hI.w2]
  have hsz3 : Nat.size (s3.w 54) ≤ p.lN := by rw [v3]; exact Nat.size_le.mpr hpos
  refine fw_seq (fw_mono (mulB_fr 44 2 54 (by unfold TM; decide) (by decide) s3
    (by rw [e2]; exact hbW) (by rw [v3]; exact hposW)
    (by rw [e2, v3]; omega)) (fun _ h => h) (Nat.mul_le_mul_right _ (by omega))) ?_
  rintro s4 ⟨hf4, v4, hda4⟩
  rw [e2, v3] at v4
  have c4 : ∀ j : Wd, ¬ (j = 44 ∨ TM j) → s4.w j = s3.w j := hf4.1
  have hF4 : Fr ScD s0 s4 := hF3.trans (hf4.mono (fun j hj => by
    rcases hj with rfl | h
    · unfold ScD; decide
    · exact TM_ScD j h))
  have k4 : ∀ j : Wd, j.val < 43 → s4.w j = st.w j := fun j hj => by
    rw [hF4.1 j (by simp [ScD]; omega)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have g49 : s4.w 49 = p.xOf i := by
    rw [c4 49 (by unfold TM; decide), c3 49 (by decide), c2 49 (by unfold TS; decide), v49]
  have e5 : s4.w 5 = W := by rw [k4 5 (by decide), hI.w5]
  have hlogW : Nat.size W ≤ Nat.log 2 W + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) _)
  refine fw_seq (fw_mono (mulB_fr 45 49 5 (by unfold TM; decide) (by decide) s4
    (by rw [g49]; exact hxW) (by rw [e5]; exact hWW)
    (by rw [g49, e5]; omega)) (fun _ h => h) (Nat.mul_le_mul_right _ (by rw [e5]; omega))) ?_
  rintro s5 ⟨hf5, v5, hda5⟩
  rw [g49, e5] at v5
  have c5 : ∀ j : Wd, ¬ (j = 45 ∨ TM j) → s5.w j = s4.w j := hf5.1
  have hF5 : Fr ScD s0 s5 := hF4.trans (hf5.mono (fun j hj => by
    rcases hj with rfl | h
    · unfold ScD; decide
    · exact TM_ScD j h))
  have k5 : ∀ j : Wd, j.val < 43 → s5.w j = st.w j := fun j hj => by
    rw [hF5.1 j (by simp [ScD]; omega)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have g5_49 : s5.w 49 = p.xOf i := by rw [c5 49 (by unfold TM; decide), g49]
  have g5_50 : s5.w 50 = p.kOf i := by
    rw [c5 50 (by unfold TM; decide), c4 50 (by unfold TM; decide), c3 50 (by decide),
      c2 50 (by unfold TS; decide), v50]
  have g5_52 : s5.w 52 = p.bOf i := by
    rw [c5 52 (by unfold TM; decide), c4 52 (by unfold TM; decide), c3 52 (by decide),
      c2 52 (by unfold TS; decide), v52]
  have g5_54 : s5.w 54 = p.pos i := by
    rw [c5 54 (by unfold TM; decide), c4 54 (by unfold TM; decide), v3]
  have g5_44 : s5.w 44 = b * p.pos i := by rw [c5 44 (by unfold TM; decide), v4]
  have g5_34 : s5.w 34 = p.P := by rw [k5 34 (by decide), hI.w34]
  have g5_1 : s5.w 1 = n := by rw [k5 1 (by decide), hI.w1]
  have g5_2 : s5.w 2 = b := by rw [k5 2 (by decide), hI.w2]
  have g5_5 : s5.w 5 = W := by rw [k5 5 (by decide), hI.w5]
  have hsum : b * p.pos i + p.xOf i * W < 2 ^ W := by omega
  refine fw_seq (ops_fr ScD [.add 44 44 45,
    .eqz 43 50, .eqz 58 52, .band 43 43 58, .lt 58 49 34, .band 43 43 58,
    .lt 58 54 1, .band 43 43 58, .lt 58 45 2, .band 43 43 58, .lt 58 2 45]
    (by intro o ho; simp at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [OkOp]; unfold ScD; decide))
    rfl (by simp) s5) ?_
  rintro s6 ⟨rfl, hf6⟩
  have g5_45 : s5.w 45 = p.xOf i * W := v5
  set L6 : List Op := [.add 44 44 45,
    .eqz 43 50, .eqz 58 52, .band 43 43 58, .lt 58 49 34, .band 43 43 58,
    .lt 58 54 1, .band 43 43 58, .lt 58 45 2, .band 43 43 58, .lt 58 2 45] with hL6
  have w6 : ∀ j : Wd, j ≠ 43 → j ≠ 44 → j ≠ 58 → (applyAll x W L6 s5).w j = s5.w j := by
    intro j h1 h2 h3; simp [hL6, applyAll_cons, Op.apply, h1, h2, h3]
  have v6_44 : (applyAll x W L6 s5).w 44 = p.om.a i := by
    simp [hL6, applyAll_cons, Op.apply, g5_44, g5_45]
    rw [Nat.mod_eq_of_lt hsum]; show _ = p.pos i * b + p.xOf i * W
    ring
  have v6_43 : (applyAll x W L6 s5).w 43 = (p.om.act i).toNat := by
    simp only [hL6, applyAll_cons, applyAll_nil, Op.apply, set_w]
    simp only [Fin.reduceEq, if_true, if_false, g5_50, g5_52, g5_49, g5_34, g5_54, g5_1, g5_45,
      g5_2, band01]
    have hact : (p.om.act i).toNat = if ((((p.kOf i = 0 ∧ p.bOf i = 0) ∧ p.xOf i < p.P) ∧
        p.pos i < n) ∧ p.xOf i * W < b) then 1 else 0 := by
      have e1 : p.n = n := rfl
      have e2 : p.b = b := rfl
      simp only [Prm.om, e1, e2, hpW]
      by_cases h1 : p.kOf i = 0 <;> by_cases h2 : p.bOf i = 0 <;>
        by_cases h3 : p.xOf i < p.P <;> by_cases h4 : p.pos i < n <;>
        by_cases h5 : p.xOf i * W < b <;> simp [h1, h2, h3, h4, h5]
    rw [hact]
  have v6_58 : (applyAll x W L6 s5).w 58 = if b < p.xOf i * W then 1 else 0 := by
    simp [hL6, applyAll_cons, Op.apply, g5_2, g5_45]
  set s6 := applyAll x W L6 s5 with hs6
  have hF6 : Fr ScD s0 s6 := hF5.trans hf6
  have g6_2 : s6.w 2 = b := by rw [w6 2 (by decide) (by decide) (by decide), g5_2]
  have g6_45 : s6.w 45 = p.xOf i * W := by rw [w6 45 (by decide) (by decide) (by decide), g5_45]
  have g6_5 : s6.w 5 = W := by rw [w6 5 (by decide) (by decide) (by decide), g5_5]
  set v := b - p.xOf i * W with hv
  refine fw_seq (Q1 := fun s => s = s6.set 46 v) (fw_ite (c := opCost W S) (fun h => ?_) (fun h => ?_)) ?_
  · refine fw_mono (fw_ops [.zero 46] rfl (by simp) s6) ?_ (by simp)
    rintro s rfl
    have hlt : b < p.xOf i * W := by
      rw [v6_58] at h; by_contra hc; rw [if_neg hc] at h; simp at h
    simp only [applyAll_cons, applyAll_nil, Op.apply]
    rw [show v = 0 by omega]
  · refine fw_mono (fw_ops [.sub 46 2 45] rfl (by simp) s6) ?_ (by simp)
    rintro s rfl
    have hlt : ¬ b < p.xOf i * W := by
      intro hc; rw [v6_58, if_pos hc] at h; simp at h
    simp only [applyAll_cons, applyAll_nil, Op.apply]
    rw [g6_2, g6_45, sub_mod_eq (by omega) hbW]
  rintro s7 rfl
  refine fw_seq (fw_ops [.lt 58 5 46] rfl (by simp) _) ?_
  rintro s8 rfl
  have v8 : (applyAll x W [.lt 58 5 46] (s6.set 46 v)).w 58 = if W < v then 1 else 0 := by
    simp [applyAll_cons, Op.apply, g6_5]
  refine fw_seq (Q1 := fun s => s = (applyAll x W [.lt 58 5 46] (s6.set 46 v)).set 46 (min W v))
    (fw_ite (c := opCost W S) (fun h => ?_) (fun h => ?_)) ?_
  · refine fw_mono (fw_ops [.copy 46 5] rfl (by simp) _) ?_ (by simp)
    rintro s rfl
    have hlt : W < v := by
      rw [v8] at h; by_contra hc; rw [if_neg hc] at h; simp at h
    simp only [applyAll_cons, applyAll_nil, Op.apply]
    rw [min_eq_left hlt.le]
    simp [g6_5]
  · refine fw_mono (fw_ops [.copy 46 46] rfl (by simp) _) ?_ (by simp)
    rintro s rfl
    have hlt : ¬ W < v := by
      intro hc; rw [v8, if_pos hc] at h; simp at h
    simp only [applyAll_cons, applyAll_nil, Op.apply]
    rw [min_eq_right (by omega)]
    simp
  rintro s9 rfl
  refine fw_mono (ops_fr ScD [.zero 45] (by intro o ho; simp at ho; subst ho; simp only [OkOp]; unfold ScD; decide)
    rfl (by simp) _) ?_ (by simp)
  rintro s10 ⟨rfl, hf10⟩
  have hfin : ∀ j : Wd, (applyAll x W [.zero 45] ((applyAll x W [.lt 58 5 46] (s6.set 46 v)).set 46
      (min W v))).w j = if j = 45 then 0 else if j = 46 then min W v else if j = 58 then
      (if W < v then 1 else 0) else s6.w j := by
    intro j
    by_cases h1 : j = 45
    · subst h1; simp [applyAll_cons, Op.apply]
    · by_cases h2 : j = 46
      · subst h2; simp [applyAll_cons, Op.apply]
      · by_cases h3 : j = 58
        · subst h3; simp [applyAll_cons, Op.apply, g6_5]
        · simp [applyAll_cons, Op.apply, h1, h2, h3]
  refine ⟨hF6.trans (Fr.trans ?_ hf10), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨fun j hj => ?_, rfl, rfl⟩
    have h46 : j ≠ 46 := fun e => hj (by subst e; unfold ScD; decide)
    have h58 : j ≠ 58 := fun e => hj (by subst e; unfold ScD; decide)
    simp [applyAll_cons, Op.apply, h46, h58]
  · rw [hfin]; simp only [Fin.reduceEq, if_false]; exact v6_43
  · rw [hfin]; simp only [Fin.reduceEq, if_false]; exact v6_44
  · rw [hfin]; simp only [if_true]; rfl
  · rw [hfin]; simp only [Fin.reduceEq, if_false, if_true]
    show _ = min p.W (p.b - p.xOf i * p.W)
    rw [hpW]; rfl
  · intro j h1 h2
    rw [hfin]
    have h58 : j ≠ 58 := ne_of_val (by omega)
    simp only [h58, if_false]
    split_ifs with h3 h4
    · exact Nat.two_pow_pos W
    · exact lt_of_le_of_lt (min_le_left _ _) hWW
    · by_cases h5 : j = 43
      · subst h5; rw [v6_43]; cases p.om.act i <;> simp [Nat.one_lt_two_pow_iff] <;> omega
      · by_cases h6 : j = 44
        · subst h6; rw [v6_44]; show p.pos i * b + p.xOf i * W < 2 ^ W; rw [mul_comm]; exact hsum
        · have h7 : j ≠ 59 := ne_of_val (by omega)
          have h78 : j = 47 ∨ j = 48 := by
            rcases j with ⟨v, hv⟩; simp only [Fin.ext_iff] at h3 h4 h5 h6 ⊢; simp at h3 h4 h5 h6 h1 h2 ⊢
            omega
          have hs : s6.w j = st.w j := by
            rw [w6 j h5 h6 h58]
            rcases h78 with rfl | rfl
            · rw [c5 47 (by unfold TM; decide), c4 47 (by unfold TM; decide), c3 47 (by decide),
                c2 47 (by unfold TS; decide), hf1.1 47 (by unfold DecW TS; decide)]; simp [hs0]
            · rw [c5 48 (by unfold TM; decide), c4 48 (by unfold TM; decide), c3 48 (by decide),
                c2 48 (by unfold TS; decide), hf1.1 48 (by unfold DecW TS; decide)]; simp [hs0]
          rw [hs]; exact hb j
end RC
end CS494S
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
theorem lN_cost (n b : ℕ) : (8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 400) *
    opCost (Wof n b) (Sof n) ≤ cDof n b := by
  refine le_trans ?_ (cDof_ge n b)
  have h1 : (prmOf n b).lN ≤ Nat.log 2 n + 4 * 2 ^ Kof n := RCP.lN_le n
  have h2 : 2 ^ Kof n ≤ 4 ^ Kof n := Nat.pow_le_pow_left (by norm_num) _
  have h3 := RCP.four_K_le n
  exact Nat.mul_le_mul_right _ (by omega)
theorem dOutP_ok (x : List Bool) (n b : ℕ) :
    Desc x (Wof n b) (Sof n) (InvC n b) dOutP (fun st => st.w 41 < (prmOf n b).vc.size (prmOf n b).vc.depth)
      (fun st st' => st'.w 43 = ((prmOf n b).om.act (st.w 41)).toNat ∧
        st'.w 44 = (prmOf n b).om.a (st.w 41) ∧ st'.w 45 = (prmOf n b).om.lo (st.w 41) ∧
        st'.w 46 = (prmOf n b).om.hi (st.w 41)) (cDof n b) := by
  refine wrap_desc (cb := (8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 300) *
    opCost (Wof n b) (Sof n)) ?_ ?_ ?_
  · refine le_trans ?_ (lN_cost n b)
    have e : (8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 400) * opCost (Wof n b) (Sof n) =
      (8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 300) * opCost (Wof n b) (Sof n) +
        100 * opCost (Wof n b) (Sof n) := by ring
    omega
  · intro st s s' h hs
    rw [h 43 (by decide) (by decide), h 44 (by decide) (by decide), h 45 (by decide) (by decide),
      h 46 (by decide) (by decide)]
    exact hs
  · intro st hI hpre hb
    exact dOutB_fw st hI hpre hb
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
theorem iv_sum (p : Prm) (keys : List ℕ) (i : ℕ) :
    ∑ s ∈ Finset.range (p.vc.lanes 0 i), (p.iv keys i s).toNat * 2 ^ s =
      if p.kOf i = 0 ∧ p.bOf i = 0 ∧ p.xOf i < p.P then
        p.ext keys (p.pos i) / 2 ^ (p.xOf i * p.W) % 2 ^ p.W else 0 := by
  by_cases hc : p.kOf i = 0 ∧ p.bOf i = 0 ∧ p.xOf i < p.P
  · rw [if_pos hc]
    have hl : p.vc.lanes 0 i = p.W := by
      simp [VC.lanes, Prm.vc, hc.1, isVec]
    rw [hl]
    set v := p.ext keys (p.pos i) / 2 ^ (p.xOf i * p.W) % 2 ^ p.W with hv
    conv_rhs => rw [← CS494S.EV.DX.sum_testBit p.W v (Nat.mod_lt _ (by positivity))]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    congr 2
    simp only [Prm.iv, hc.1, hc.2.1, hc.2.2, beq_self_eq_true, decide_true, Bool.true_and, hv,
      Nat.testBit_mod_two_pow, ht, Nat.testBit_div_two_pow]
    rw [Nat.add_comm]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro t _
    have : p.iv keys i t = false := by
      simp only [Prm.iv]
      by_cases h1 : p.kOf i = 0 <;> by_cases h2 : p.bOf i = 0 <;>
        by_cases h3 : p.xOf i < p.P <;> simp_all
    simp [this]
theorem div_pow_mod_eq_zero {e j W b : ℕ} (he : e < 2 ^ b) (hj : b ≤ j) : e / 2 ^ j % 2 ^ W = 0 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) hj))]; simp
theorem pad_val {b j W : ℕ} (hj : j ≤ b) : 2 ^ b / 2 ^ j % 2 ^ W =
    if b - j < W then 2 ^ (b - j) else 0 := by
  rw [Nat.pow_div hj (by norm_num)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)
  · rw [show b - j = W + (b - j - W) by omega, pow_add]; simp
theorem key_val (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (e j W : ℕ) (he : e < n)
    (hj : j ≤ b) :
    (if b - j < W then rdBits (encodeKeys n b keys) (3 * Lof n b + 1 + e * b + j) W &&&
        (2 ^ (b - j) - 1)
      else rdBits (encodeKeys n b keys) (3 * Lof n b + 1 + e * b + j) W) =
      keys.getD e 0 / 2 ^ j % 2 ^ W := by
  have hl : e < keys.length := by rw [hk.1]; exact he
  have hkey : keys.getD e 0 < 2 ^ b := hk.2 _ (by
    rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl)
  have hL : Lof n b = Nat.log 2 (n + b) + 1 := rfl
  split_ifs with h
  · rw [RL.rdBits_and_mask _ _ _ _ h.le, hL, RL.rdBits_key n b keys e j (b - j) hl (by omega)]
    have h1 : keys.getD e 0 / 2 ^ j < 2 ^ (b - j) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show b - j + j = b by omega]
      exact hkey
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (lt_of_lt_of_le h1
      (Nat.pow_le_pow_right (by norm_num) h.le))]
  · rw [hL, RL.rdBits_key n b keys e j W hl (by omega)]
def PrW (j : Wd) : Prop := DecW j ∨ j = 44 ∨ j = 45 ∨ TM j
theorem PrW_ScD : ∀ j : Wd, PrW j → ScD j := by unfold PrW DecW TS TM ScD; decide
def prefP : Prog := seqs [decP, dshl 54 54 8, opsP [.add 54 54 53], mulB 44 2 54, mulB 45 49 5]
theorem prefP_fw {x : List Bool} {n b : ℕ} (st : St) (hI : InvC n b st)
    (hi : st.w 41 < (prmOf n b).sz) :
    Fw x (Wof n b) (Sof n) prefP (st.set 59 st.da) (fun s => Fr PrW (st.set 59 st.da) s ∧
      s.w 49 = (prmOf n b).xOf (st.w 41) ∧ s.w 50 = (prmOf n b).kOf (st.w 41) ∧
      s.w 52 = (prmOf n b).bOf (st.w 41) ∧ s.w 54 = (prmOf n b).pos (st.w 41) ∧
      s.w 44 = b * (prmOf n b).pos (st.w 41) ∧ s.w 45 = (prmOf n b).xOf (st.w 41) * Wof n b)
      (80 * opCost (Wof n b) (Sof n) + (16 * opCost (Wof n b) (Sof n) +
        (1 * opCost (Wof n b) (Sof n) + (((prmOf n b).lN + 2) * (8 * opCost (Wof n b) (Sof n)) +
        (Nat.log 2 (Wof n b) + 3) * (8 * opCost (Wof n b) (Sof n)))))) := by
  have hI0 := hI.set59 st.da
  obtain ⟨hok, hcap, hroom, hszc, hhpc, hwsz⟩ := hI.bnds
  have hlen : (st.set 59 st.da).dirty.length = capC n b := hI.dlen
  have e41 : (st.set 59 st.da).w 41 = st.w 41 := by simp
  set s0 := st.set 59 st.da with hs0
  set p := prmOf n b with hp
  set W := Wof n b with hW
  set S := Sof n with hS
  set i := st.w 41 with hi_def
  have hsz : p.sz = 2 ^ p.LS := Prm.sz_eq p hok.c0_le
  have hNeq : p.N = p.NGr * p.g := Prm.N_eq p hok.c0_le
  have hg : p.g = 2 ^ p.c0 := rfl
  have hc0 : p.c0 < W := by
    have := hok.eMax_le; unfold Prm.eMax at this; have : p.W = W := rfl; omega
  have hpW : p.W = W := rfl
  have hG := Prm.GOf_lt p i hi
  have ha := Prm.aOf_lt p i
  have hpos : p.pos i < p.N := Prm.pos_lt p _ _ hok.c0_le hG ha
  have hx := Prm.xOf_lt p i
  have hX1 : 1 ≤ p.X := Prm.X_pos p
  have hszN : p.N * p.X ≤ p.sz := by
    unfold Prm.sz; rw [hNeq]
    have := Prm.g_pos p
    have h1 : p.NGr * p.g * p.X ≤ p.NGr * p.g * p.X * (32 * p.g) :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc p.NGr * p.g * p.X ≤ p.NGr * p.g * p.X * (32 * p.g) := h1
      _ = p.NGr * (32 * p.g * p.g * p.X) := by ring
  have hbits := hok.bits
  have hPX := hok.P_le
  have hW4 := hok.W_ge
  have hbXW : b + 1 ≤ p.X * W := by
    have hpb : p.b = b := rfl
    have h1 : p.P * p.W ≤ p.X * p.W := Nat.mul_le_mul_right _ hPX
    rw [hpW] at h1 hbits; rw [hpb] at hbits
    omega
  have hAW : b * p.pos i + p.xOf i * W < p.N * p.X * W := by
    have h1 : b * p.pos i ≤ p.X * W * p.pos i := Nat.mul_le_mul_right _ (by omega)
    have h2 : p.xOf i * W < p.X * W := Nat.mul_lt_mul_of_pos_right hx (by omega)
    have h3 : p.X * W * (p.pos i + 1) ≤ p.X * W * p.N := Nat.mul_le_mul_left _ hpos
    nlinarith
  have hNXW : p.N * p.X * W < 2 ^ W := by
    have h1 : p.N * p.X * W ≤ W * p.sz := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hszN
    rw [hsz] at h1
    exact lt_of_le_of_lt (le_trans h1 hwsz) hcap
  have hXW1 : 1 ≤ p.X * W := Nat.mul_le_mul hX1 (show 1 ≤ W by omega)
  have hN1 : 1 ≤ p.N := by omega
  have hNle : p.N ≤ p.N * p.X * W := by
    calc p.N = p.N * 1 := (mul_one _).symm
      _ ≤ p.N * (p.X * W) := Nat.mul_le_mul_left _ hXW1
      _ = _ := by ring
  have hXWle : p.X * W ≤ p.N * p.X * W := by
    calc p.X * W = 1 * (p.X * W) := (one_mul _).symm
      _ ≤ p.N * (p.X * W) := Nat.mul_le_mul_right _ hN1
      _ = _ := by ring
  have hXle' : p.X ≤ p.X * W := Nat.le_mul_of_pos_right _ (by omega)
  have hposW : p.pos i < 2 ^ W := by omega
  have hbW : b < 2 ^ W := by omega
  have hxW : p.xOf i < 2 ^ W := by omega
  have hWW : W < 2 ^ W := Nat.lt_two_pow_self
  refine fw_seq (decP_fw s0 hI0 (by rw [e41]; exact hi)) ?_
  rintro s1 ⟨hf1, hda1, v49, v50, v52, v53, v54⟩
  rw [e41] at v49 v50 v52 v53 v54
  have hF1 : Fr ScD s0 s1 := hf1.mono DecW_ScD
  have u1 : ∀ j : Wd, ¬ ScD j → s1.w j = s0.w j := hF1.1
  have k1 : ∀ j : Wd, j.val < 43 → s1.w j = st.w j := fun j hj => by
    rw [u1 j (by simp [ScD]; omega)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have hlen1 : s1.dirty.length = capC n b := by rw [hF1.2.1, hlen]
  refine fw_seq (dshl_fr 54 54 8 (by simp [TS]) (by simp [TS]) s1
    (by rw [k1 20 (by decide), k1 8 (by decide), hI.w20, hI.w8, hlen1]
        have : c0of n = p.c0 := rfl
        omega)
    (by rw [hlen1]; exact hcap)
    (by rw [v54, k1 8 (by decide), hI.w8, show c0of n = p.c0 from rfl, ← hg]
        exact lt_of_le_of_lt (Nat.le_add_right _ _) hposW)) ?_
  rintro s2 ⟨hf2, v2, hda2⟩
  rw [v54, k1 8 (by decide), hI.w8, show c0of n = p.c0 from rfl, ← hg] at v2
  have c2 : ∀ j : Wd, ¬ (j = 54 ∨ TS j) → s2.w j = s1.w j := hf2.1
  have hF2 : Fr ScD s0 s2 := hF1.trans (hf2.mono (fun j hj => by
    rcases hj with rfl | h
    · unfold ScD; decide
    · exact TS_ScD j h))
  refine fw_seq (ops_fr ScD [.add 54 54 53] (by intro o ho; simp at ho; subst ho; simp [OkOp, ScD])
    rfl (by simp) s2) ?_
  rintro s3 ⟨rfl, hf3⟩
  have v3 : (applyAll x W [.add 54 54 53] s2).w 54 = p.pos i := by
    simp [applyAll_cons, Op.apply, v2, c2 53 (by simp [TS]), v53]
    exact Nat.mod_eq_of_lt hposW
  set s3 := applyAll x W [.add 54 54 53] s2 with hs3
  have c3 : ∀ j : Wd, j ≠ 54 → s3.w j = s2.w j := fun j hj => by
    rw [hs3]; simp [applyAll_cons, Op.apply, hj]
  have hF3 : Fr ScD s0 s3 := hF2.trans hf3
  have k3 : ∀ j : Wd, j.val < 43 → s3.w j = st.w j := fun j hj => by
    rw [hF3.1 j (by simp [ScD]; omega)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have e2 : s3.w 2 = b := by rw [k3 2 (by decide), hI.w2]
  have hsz3 : Nat.size (s3.w 54) ≤ p.lN := by rw [v3]; exact Nat.size_le.mpr hpos
  refine fw_seq (fw_mono (mulB_fr 44 2 54 (by unfold TM; decide) (by decide) s3
    (by rw [e2]; exact hbW) (by rw [v3]; exact hposW)
    (by rw [e2, v3]; omega)) (fun _ h => h) (Nat.mul_le_mul_right _ (by omega))) ?_
  rintro s4 ⟨hf4, v4, hda4⟩
  rw [e2, v3] at v4
  have c4 : ∀ j : Wd, ¬ (j = 44 ∨ TM j) → s4.w j = s3.w j := hf4.1
  have hF4 : Fr ScD s0 s4 := hF3.trans (hf4.mono (fun j hj => by
    rcases hj with rfl | h
    · unfold ScD; decide
    · exact TM_ScD j h))
  have k4 : ∀ j : Wd, j.val < 43 → s4.w j = st.w j := fun j hj => by
    rw [hF4.1 j (by simp [ScD]; omega)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have g49 : s4.w 49 = p.xOf i := by
    rw [c4 49 (by unfold TM; decide), c3 49 (by decide), c2 49 (by unfold TS; decide), v49]
  have e5 : s4.w 5 = W := by rw [k4 5 (by decide), hI.w5]
  have hlogW : Nat.size W ≤ Nat.log 2 W + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) _)
  refine fw_mono (fw_mono (mulB_fr 45 49 5 (by unfold TM; decide) (by decide) s4
    (by rw [g49]; exact hxW) (by rw [e5]; exact hWW)
    (by rw [g49, e5]; omega)) (fun _ h => h) (Nat.mul_le_mul_right _ (by rw [e5]; omega))) ?_ le_rfl
  rintro s5 ⟨hf5, v5, hda5⟩
  rw [g49, e5] at v5
  have c5 : ∀ j : Wd, ¬ (j = 45 ∨ TM j) → s5.w j = s4.w j := hf5.1
  have hF5 : Fr ScD s0 s5 := hF4.trans (hf5.mono (fun j hj => by
    rcases hj with rfl | h
    · unfold ScD; decide
    · exact TM_ScD j h))
  have k5 : ∀ j : Wd, j.val < 43 → s5.w j = st.w j := fun j hj => by
    rw [hF5.1 j (by simp [ScD]; omega)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have g5_49 : s5.w 49 = p.xOf i := by rw [c5 49 (by unfold TM; decide), g49]
  have g5_50 : s5.w 50 = p.kOf i := by
    rw [c5 50 (by unfold TM; decide), c4 50 (by unfold TM; decide), c3 50 (by decide),
      c2 50 (by unfold TS; decide), v50]
  have g5_52 : s5.w 52 = p.bOf i := by
    rw [c5 52 (by unfold TM; decide), c4 52 (by unfold TM; decide), c3 52 (by decide),
      c2 52 (by unfold TS; decide), v52]
  have g5_54 : s5.w 54 = p.pos i := by
    rw [c5 54 (by unfold TM; decide), c4 54 (by unfold TM; decide), v3]
  have g5_44 : s5.w 44 = b * p.pos i := by rw [c5 44 (by unfold TM; decide), v4]
  have g5_34 : s5.w 34 = p.P := by rw [k5 34 (by decide), hI.w34]
  have g5_1 : s5.w 1 = n := by rw [k5 1 (by decide), hI.w1]
  have g5_2 : s5.w 2 = b := by rw [k5 2 (by decide), hI.w2]
  have g5_5 : s5.w 5 = W := by rw [k5 5 (by decide), hI.w5]
  refine ⟨?_, g5_49, g5_50, g5_52, g5_54, g5_44, v5⟩
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · have h1 : ¬ (j = 45 ∨ TM j) := fun h => hj (by rcases h with h | h <;> simp [PrW, h])
    have h2 : ¬ (j = 44 ∨ TM j) := fun h => hj (by rcases h with h | h <;> simp [PrW, h])
    have h3 : j ≠ 54 := fun h => hj (by subst h; unfold PrW DecW TS TM; decide)
    have h4 : ¬ (j = 54 ∨ TS j) := fun h => hj (by
      rcases h with h | h
      · subst h; unfold PrW DecW TS TM; decide
      · exact Or.inl (Or.inr (Or.inr h)))
    rw [c5 j h1, c4 j h2, c3 j h3, c2 j h4, hf1.1 j (fun h => hj (Or.inl h))]
  · rw [hf5.2.1, hf4.2.1, hf3.2.1, hf2.2.1, hf1.2.1]
  · rw [hf5.2.2, hf4.2.2, hf3.2.2, hf2.2.2, hf1.2.2]
end RC
end CS494S
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def keyB : Prog := seqs [opsP [.add 44 44 45, .add 44 44 3, .setIA 44, .loadIn 48],
  .ite 47 (seqs [opsP [.zero 51, .inc 51], dshl 51 51 46, opsP [.dec 51, .band 48 48 51]])
    (opsP [.copy 48 48])]
def padB : Prog := .ite 47 (seqs [opsP [.zero 48, .inc 48], dshl 48 48 46]) (opsP [.zero 48])
def dInB : Prog := seqs [prefP,
  opsP [.eqz 43 50, .eqz 58 52, .band 43 43 58, .lt 58 49 34, .band 43 43 58,
    .lt 55 2 45, .sub 46 2 45, .lt 47 46 5, .lt 58 54 1],
  .ite 55 (opsP [.zero 48]) (.ite 58 keyB padB),
  .ite 43 (opsP [.copy 43 48]) (opsP [.zero 43]),
  opsP [.zero 44, .zero 45, .zero 46, .zero 47, .zero 48]]
def dInP : Prog := wrapD dInB
theorem keyB_fw {x : List Bool} {W S : ℕ} (s : St) (hW : 1 ≤ W)
    (h20 : s.w 46 < W → s.w 20 + s.w 46 + W ≤ s.dirty.length) (hlt : s.dirty.length < 2 ^ W)
    (h47 : s.w 47 % 2 = 1 ↔ s.w 46 < W)
    (hA : s.w 44 + s.w 45 + s.w 3 < 2 ^ W) (h44 : s.w 44 + s.w 45 < 2 ^ W) :
    Fw x W S keyB s (fun s' => Fr ScD s s' ∧ s'.w 43 = s.w 43 ∧
      s'.w 48 = (if s.w 46 < W then
        rdBits x (s.w 44 + s.w 45 + s.w 3) W &&& (2 ^ s.w 46 - 1)
        else rdBits x (s.w 44 + s.w 45 + s.w 3) W)) (24 * opCost W S + ctlCost) := by
  have e : 24 * opCost W S + ctlCost = 4 * opCost W S + (20 * opCost W S + ctlCost) := by ring
  rw [e]
  refine fw_seq (ops_fr ScD [.add 44 44 45, .add 44 44 3, .setIA 44, .loadIn 48]
    (by intro o ho; simp at ho
        rcases ho with rfl | rfl | rfl | rfl <;> (simp only [OkOp]; try (unfold ScD; decide)))
    rfl (by simp) s) ?_
  rintro s1 ⟨rfl, hf1⟩
  have hm1 : (s.w 44 + s.w 45) % 2 ^ W = s.w 44 + s.w 45 := Nat.mod_eq_of_lt h44
  have hm2 : (s.w 44 + s.w 45 + s.w 3) % 2 ^ W = s.w 44 + s.w 45 + s.w 3 := Nat.mod_eq_of_lt hA
  have w48 : (applyAll x W [.add 44 44 45, .add 44 44 3, .setIA 44, .loadIn 48] s).w 48 =
      rdBits x (s.w 44 + s.w 45 + s.w 3) W := by
    simp [applyAll_cons, Op.apply, hm1, hm2]
  have wo : ∀ j : Wd, j ≠ 44 → j ≠ 48 →
      (applyAll x W [.add 44 44 45, .add 44 44 3, .setIA 44, .loadIn 48] s).w j = s.w j := by
    intro j h1 h2; simp [applyAll_cons, Op.apply, h1, h2]
  set s1 := applyAll x W [.add 44 44 45, .add 44 44 3, .setIA 44, .loadIn 48] s with hs1
  refine fw_ite (c := 20 * opCost W S) (fun h => ?_) (fun h => ?_)
  · have hr : s.w 46 < W := (h47.mp (by rw [← wo 47 (by decide) (by decide)]; exact h))
    have e2 : 20 * opCost W S = 2 * opCost W S + (16 * opCost W S + 2 * opCost W S) := by ring
    rw [e2]
    refine fw_seq (ops_fr ScD [.zero 51, .inc 51]
      (by intro o ho; simp at ho; rcases ho with rfl | rfl <;> (simp only [OkOp]; unfold ScD; decide))
      rfl (by simp) s1) ?_
    rintro s2 ⟨rfl, hf2⟩
    have hW1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
    have v51 : (applyAll x W [.zero 51, .inc 51] s1).w 51 = 1 := by
      simp [applyAll_cons, Op.apply, Nat.mod_eq_of_lt hW1]
    have u2 : ∀ j : Wd, j ≠ 51 → (applyAll x W [.zero 51, .inc 51] s1).w j = s1.w j := by
      intro j hj; simp [applyAll_cons, Op.apply, hj]
    set s2 := applyAll x W [.zero 51, .inc 51] s1 with hs2
    have g46 : s2.w 46 = s.w 46 := by rw [u2 46 (by decide), wo 46 (by decide) (by decide)]
    have g20 : s2.w 20 = s.w 20 := by rw [u2 20 (by decide), wo 20 (by decide) (by decide)]
    have gd : s2.dirty = s.dirty := by rw [hf2.2.1, hf1.2.1]
    refine fw_seq (dshl_fr 51 51 46 (by unfold TS; decide) (by unfold TS; decide) s2
      (by rw [g46, g20, gd]; exact h20 hr) (by rw [gd]; exact hlt)
      (by rw [v51, g46, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hr)) ?_
    rintro s3 ⟨hf3, v3, _⟩
    rw [v51, g46, one_mul] at v3
    refine fw_mono (ops_fr ScD [.dec 51, .band 48 48 51]
      (by intro o ho; simp at ho; rcases ho with rfl | rfl <;> (simp only [OkOp]; unfold ScD; decide))
      rfl (by simp) s3) ?_ (by simp)
    rintro s4 ⟨rfl, hf4⟩
    have c3 : ∀ j : Wd, ¬ (j = 51 ∨ TS j) → s3.w j = s2.w j := hf3.1
    have g48 : s3.w 48 = rdBits x (s.w 44 + s.w 45 + s.w 3) W := by
      rw [c3 48 (by unfold TS; decide), u2 48 (by decide), w48]
    refine ⟨hf1.trans (hf2.trans (hf3.mono (fun j hj => by
      rcases hj with rfl | h
      · unfold ScD; decide
      · exact TS_ScD j h)) |>.trans hf4), ?_, ?_⟩
    · simp [applyAll_cons, Op.apply]
      rw [c3 43 (by unfold TS; decide), u2 43 (by decide), wo 43 (by decide) (by decide)]
    · simp [applyAll_cons, Op.apply, v3, g48, hr]
      rw [dec_mod Nat.one_le_two_pow (Nat.pow_lt_pow_right (by norm_num) hr)]
      exact Nat.and_two_pow_sub_one_eq_mod _ _
  · have hr : ¬ s.w 46 < W := fun hc => by
      have := h47.mpr hc; rw [wo 47 (by decide) (by decide)] at h; omega
    refine fw_mono (ops_fr ScD [.copy 48 48]
      (by intro o ho; simp at ho; subst ho; simp only [OkOp]; unfold ScD; decide)
      rfl (by simp) s1) ?_ (by simp only [List.length_cons, List.length_nil]; omega)
    rintro s2 ⟨rfl, hf2⟩
    refine ⟨hf1.trans hf2, ?_, ?_⟩
    · simp [applyAll_cons, Op.apply]; rw [wo 43 (by decide) (by decide)]
    · simp [applyAll_cons, Op.apply, w48, hr]
theorem padB_fw {x : List Bool} {W S : ℕ} (s : St) (hW : 1 ≤ W)
    (h20 : s.w 46 < W → s.w 20 + s.w 46 + W ≤ s.dirty.length) (hlt : s.dirty.length < 2 ^ W)
    (h47 : s.w 47 % 2 = 1 ↔ s.w 46 < W) :
    Fw x W S padB s (fun s' => Fr ScD s s' ∧ s'.w 43 = s.w 43 ∧
      s'.w 48 = (if s.w 46 < W then 2 ^ s.w 46 else 0)) (18 * opCost W S + ctlCost) := by
  refine fw_ite (c := 18 * opCost W S) (fun h => ?_) (fun h => ?_)
  · have hr : s.w 46 < W := h47.mp h
    rw [show 18 * opCost W S = 2 * opCost W S + 16 * opCost W S by ring]
    refine fw_seq (ops_fr ScD [.zero 48, .inc 48]
      (by intro o ho; simp at ho; rcases ho with rfl | rfl <;> (simp only [OkOp]; unfold ScD; decide))
      rfl (by simp) s) ?_
    rintro s2 ⟨rfl, hf2⟩
    have hW1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
    have v48 : (applyAll x W [.zero 48, .inc 48] s).w 48 = 1 := by
      simp [applyAll_cons, Op.apply, Nat.mod_eq_of_lt hW1]
    have u2 : ∀ j : Wd, j ≠ 48 → (applyAll x W [.zero 48, .inc 48] s).w j = s.w j := by
      intro j hj; simp [applyAll_cons, Op.apply, hj]
    set s2 := applyAll x W [.zero 48, .inc 48] s with hs2
    have g46 : s2.w 46 = s.w 46 := u2 46 (by decide)
    have g20 : s2.w 20 = s.w 20 := u2 20 (by decide)
    refine fw_mono (dshl_fr 48 48 46 (by unfold TS; decide) (by unfold TS; decide) s2
      (by rw [g46, g20, hf2.2.1]; exact h20 hr) (by rw [hf2.2.1]; exact hlt)
      (by rw [v48, g46, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hr)) ?_ le_rfl
    rintro s3 ⟨hf3, v3, _⟩
    rw [v48, g46, one_mul] at v3
    refine ⟨hf2.trans (hf3.mono (fun j hj => by
      rcases hj with rfl | h
      · unfold ScD; decide
      · exact TS_ScD j h)), ?_, ?_⟩
    · rw [hf3.1 43 (by unfold TS; decide), u2 43 (by decide)]
    · rw [v3, if_pos hr]
  · have hr : ¬ s.w 46 < W := fun hc => by have := h47.mpr hc; omega
    refine fw_mono (ops_fr ScD [.zero 48]
      (by intro o ho; simp at ho; subst ho; simp only [OkOp]; unfold ScD; decide)
      rfl (by simp) s) ?_ (by simp only [List.length_cons, List.length_nil]; omega)
    rintro s2 ⟨rfl, hf2⟩
    refine ⟨hf2, ?_, ?_⟩
    · simp [applyAll_cons, Op.apply]
    · simp [applyAll_cons, Op.apply, hr]
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
theorem PrW_lt : ∀ j : Wd, j.val < 43 → ¬ PrW j := by unfold PrW DecW TS TM; decide
theorem dInB_fw {n b : ℕ} (keys : List ℕ) (hk : IsKeyList n b keys) (st : St) (hI : InvC n b st)
    (hi : st.w 41 < (prmOf n b).sz) :
    Fw (encodeKeys n b keys) (Wof n b) (Sof n) dInB (st.set 59 st.da)
      (fun s => Fr ScD (st.set 59 st.da) s ∧
        s.w 43 = (if (prmOf n b).kOf (st.w 41) = 0 ∧ (prmOf n b).bOf (st.w 41) = 0 ∧
          (prmOf n b).xOf (st.w 41) < (prmOf n b).P then
          (prmOf n b).ext keys ((prmOf n b).pos (st.w 41)) /
            2 ^ ((prmOf n b).xOf (st.w 41) * Wof n b) % 2 ^ Wof n b else 0) ∧
        ∀ i : Wd, 43 ≤ i.val → i.val < 49 → s.w i < 2 ^ Wof n b)
      ((8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 300) * opCost (Wof n b) (Sof n)) := by
  obtain ⟨hok, hcap, hroom, hszc, hhpc, hwsz⟩ := hI.bnds
  have hlen : (st.set 59 st.da).dirty.length = capC n b := hI.dlen
  set s0 := st.set 59 st.da with hs0
  set p := prmOf n b with hp
  set W := Wof n b with hW
  set S := Sof n with hS
  set x := encodeKeys n b keys with hx
  set i := st.w 41 with hi_def
  have hpW : p.W = W := rfl
  have hpn : p.n = n := rfl
  have hpb : p.b = b := rfl
  have hW16 : 16 ≤ W := by rw [hW]; unfold Wof Lof; omega
  have hctl : ctlCost ≤ opCost W S := by unfold ctlCost opCost; omega
  have hWW : W < 2 ^ W := Nat.lt_two_pow_self
  have hbcap : n * b + 8 * W ≤ capC n b := hroom
  have hcW : capC n b < 2 ^ W := hcap
  have hext : p.ext keys (p.pos i) < 2 ^ (b + 1) := by
    unfold Prm.ext
    split_ifs with h
    · have hl : p.pos i < keys.length := by rw [hk.1]; exact h
      have := hk.2 (keys.getD (p.pos i) 0)
        (by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl)
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine fw_mono (c := (80 * opCost W S + (16 * opCost W S + (1 * opCost W S +
      ((p.lN + 2) * (8 * opCost W S) + (Nat.log 2 W + 3) * (8 * opCost W S))))) +
      (9 * opCost W S + ((24 * opCost W S + 2 * ctlCost + ctlCost) +
        ((opCost W S + ctlCost) + 5 * opCost W S)))) ?_ (fun _ h => h) ?_
  swap
  · have e : (80 * opCost W S + (16 * opCost W S + (1 * opCost W S +
      ((p.lN + 2) * (8 * opCost W S) + (Nat.log 2 W + 3) * (8 * opCost W S))))) +
      (9 * opCost W S + ((24 * opCost W S + 2 * ctlCost + ctlCost) +
        ((opCost W S + ctlCost) + 5 * opCost W S))) =
      (8 * p.lN + 8 * Nat.log 2 W + 176) * opCost W S + 4 * ctlCost := by ring
    rw [e]
    have e3 : (8 * p.lN + 8 * Nat.log 2 W + 180) * opCost W S ≤
        (8 * p.lN + 8 * Nat.log 2 W + 300) * opCost W S := Nat.mul_le_mul_right _ (by omega)
    have e2 : (8 * p.lN + 8 * Nat.log 2 W + 176) * opCost W S + 4 * opCost W S =
        (8 * p.lN + 8 * Nat.log 2 W + 180) * opCost W S := by ring
    omega
  refine fw_seq (prefP_fw (x := x) st hI hi) ?_
  rintro s5 ⟨hf5, g49, g50, g52, g54, g44, g45⟩
  have k5 : ∀ j : Wd, j.val < 43 → s5.w j = st.w j := fun j hj => by
    rw [hf5.1 j (PrW_lt j hj)]
    have : j ≠ 59 := ne_of_val (by omega)
    simp [hs0, this]
  have g34 : s5.w 34 = p.P := by rw [k5 34 (by decide), hI.w34]
  have g1 : s5.w 1 = n := by rw [k5 1 (by decide), hI.w1]
  have g2 : s5.w 2 = b := by rw [k5 2 (by decide), hI.w2]
  have g5 : s5.w 5 = W := by rw [k5 5 (by decide), hI.w5]
  have g3 : s5.w 3 = 3 * Lof n b + 1 := by rw [k5 3 (by decide), hI.w3]
  have g20 : s5.w 20 = n * b := by rw [k5 20 (by decide), hI.w20]; rfl
  have hF5 : Fr ScD s0 s5 := hf5.mono PrW_ScD
  have hlen5 : s5.dirty.length = capC n b := by rw [hF5.2.1, hlen]
  set L6 : List Op := [.eqz 43 50, .eqz 58 52, .band 43 43 58, .lt 58 49 34, .band 43 43 58,
    .lt 55 2 45, .sub 46 2 45, .lt 47 46 5, .lt 58 54 1] with hL6
  refine fw_seq (ops_fr ScD L6
    (by intro o ho; simp [hL6] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [OkOp]; unfold ScD; decide))
    rfl (by simp [hL6]) s5) ?_
  rintro s6 ⟨rfl, hf6⟩
  set xW := p.xOf i * W with hxW
  set E := p.ext keys (p.pos i) with hE
  have u6 : ∀ j : Wd, j ≠ 43 → j ≠ 46 → j ≠ 47 → j ≠ 55 → j ≠ 58 →
      (applyAll x W L6 s5).w j = s5.w j := by
    intro j h1 h2 h3 h4 h5; simp [hL6, applyAll_cons, Op.apply, h1, h2, h3, h4, h5]
  have v43 : (applyAll x W L6 s5).w 43 =
      if ((p.kOf i = 0 ∧ p.bOf i = 0) ∧ p.xOf i < p.P) then 1 else 0 := by
    simp only [hL6, applyAll_cons, applyAll_nil, Op.apply, set_w]
    simp only [Fin.reduceEq, if_true, if_false, g50, g52, g49, g34, band01]
    rfl
  have v55 : (applyAll x W L6 s5).w 55 = if b < xW then 1 else 0 := by
    simp [hL6, applyAll_cons, Op.apply, g2, g45]
  have v46 : (applyAll x W L6 s5).w 46 = (b + (2 ^ W - xW)) % 2 ^ W := by
    simp [hL6, applyAll_cons, Op.apply, g2, g45]
  have v47 : (applyAll x W L6 s5).w 47 = if (b + (2 ^ W - xW)) % 2 ^ W < W then 1 else 0 := by
    simp [hL6, applyAll_cons, Op.apply, g2, g45, g5]
  have v58 : (applyAll x W L6 s5).w 58 = if p.pos i < n then 1 else 0 := by
    simp [hL6, applyAll_cons, Op.apply, g54, g1]
    rfl
  set s6 := applyAll x W L6 s5 with hs6
  have hF6 : Fr ScD s0 s6 := hF5.trans hf6
  have hlen6 : s6.dirty.length = capC n b := by rw [hF6.2.1, hlen]
  have e44 : s6.w 44 = b * p.pos i := by
    rw [u6 44 (by decide) (by decide) (by decide) (by decide) (by decide), g44]
  have e45 : s6.w 45 = xW := by
    rw [u6 45 (by decide) (by decide) (by decide) (by decide) (by decide), g45]
  have e3 : s6.w 3 = 3 * Lof n b + 1 := by
    rw [u6 3 (by decide) (by decide) (by decide) (by decide) (by decide), g3]
  have e20 : s6.w 20 = n * b := by
    rw [u6 20 (by decide) (by decide) (by decide) (by decide) (by decide), g20]
  have hbW : b < 2 ^ W := by
    have : b ≤ n * b := Nat.le_mul_of_pos_left _ hI.n_pos
    omega
  have hL16 : 3 * Lof n b + 1 ≤ 8 * W := by rw [hW]; unfold Wof Lof; omega
  refine fw_seq (Q1 := fun s => Fr ScD s6 s ∧ s.w 43 = s6.w 43 ∧ s.w 48 = E / 2 ^ xW % 2 ^ W)
    (fw_ite (c := 24 * opCost W S + 2 * ctlCost) (fun h => ?_) (fun h => ?_)) ?_
  · have hlt : b < xW := by
      rw [v55] at h; by_contra hc; rw [if_neg hc] at h; simp at h
    refine fw_mono (ops_fr ScD [.zero 48]
      (by intro o ho; simp at ho; subst ho; simp only [OkOp]; unfold ScD; decide)
      rfl (by simp) s6) ?_ (by simp only [List.length_cons, List.length_nil]; omega)
    rintro s7 ⟨rfl, hf7⟩
    refine ⟨hf7, by simp [applyAll_cons, Op.apply], ?_⟩
    simp only [applyAll_cons, applyAll_nil, Op.apply, set_w, if_pos rfl]
    exact (div_pow_mod_eq_zero hext (by omega)).symm
  · have hle : xW ≤ b := by
      by_contra hc; rw [v55, if_pos (by omega)] at h; simp at h
    have w46 : s6.w 46 = b - xW := by rw [v46, sub_mod_eq hle hbW]
    have h47 : s6.w 47 % 2 = 1 ↔ s6.w 46 < W := by
      rw [v47, ← v46]; split_ifs with h' <;> simp [h']
    have h20 : s6.w 46 < W → s6.w 20 + s6.w 46 + W ≤ s6.dirty.length := by
      intro hr; rw [e20, hlen6]
      have : n * b + 8 * W ≤ capC n b := hbcap
      omega
    rw [show 24 * opCost W S + 2 * ctlCost = (24 * opCost W S + ctlCost) + ctlCost by ring]
    refine fw_ite (c := 24 * opCost W S + ctlCost) (fun h' => ?_) (fun h' => ?_)
    · have hpn' : p.pos i < n := by
        rw [v58] at h'; by_contra hc; rw [if_neg hc] at h'; simp at h'
      have hA : s6.w 44 + s6.w 45 + s6.w 3 < 2 ^ W := by
        rw [e44, e45, e3]
        have h1 : b * (p.pos i + 1) ≤ b * n := Nat.mul_le_mul_left b hpn'
        rw [Nat.mul_succ, Nat.mul_comm b n] at h1
        omega
      refine fw_mono (keyB_fw s6 (by omega) h20 (by rw [hlen6]; exact hcW) h47 hA (by omega)) ?_ le_rfl
      rintro s7 ⟨hf7, h43, h48⟩
      refine ⟨hf7, h43, ?_⟩
      rw [h48, e44, e45, e3, w46]
      have ea : b * p.pos i + xW + (3 * Lof n b + 1) = 3 * Lof n b + 1 + p.pos i * b + xW := by ring
      rw [ea, key_val n b keys hk (p.pos i) xW W hpn' hle, hE]
      unfold Prm.ext; rw [if_pos (by rw [hpn]; exact hpn')]
    · have hpn' : ¬ p.pos i < n := by
        intro hc; rw [v58, if_pos hc] at h'; simp at h'
      refine fw_mono (padB_fw s6 (by omega) h20 (by rw [hlen6]; exact hcW) h47) ?_
        (by omega)
      rintro s7 ⟨hf7, h43, h48⟩
      refine ⟨hf7, h43, ?_⟩
      have hEv : E = 2 ^ b := by
        rw [hE]; unfold Prm.ext; rw [if_neg (by rw [hpn]; exact hpn'), hpb]
      rw [h48, w46, hEv, pad_val hle]
  rintro s7 ⟨hf7, h43, h48⟩
  set F := (p.kOf i = 0 ∧ p.bOf i = 0) ∧ p.xOf i < p.P with hF
  refine fw_seq (Q1 := fun s => Fr ScD s0 s ∧ s.w 43 = if F then E / 2 ^ xW % 2 ^ W else 0)
    (fw_ite (c := opCost W S) (fun h => ?_) (fun h => ?_)) ?_
  · have hf : F := by
      rw [h43, v43] at h; by_contra hc; rw [if_neg hc] at h; simp at h
    refine fw_mono (fw_ops [.copy 43 48] rfl (by simp) s7) ?_ (by simp)
    rintro s8 rfl
    refine ⟨hF6.trans (hf7.trans ⟨fun j hj => ?_, rfl, rfl⟩), ?_⟩
    · have : j ≠ 43 := fun e => hj (by subst e; unfold ScD; decide)
      simp [applyAll_cons, Op.apply, this]
    · simp [applyAll_cons, Op.apply, h48, hf]
  · have hf : ¬ F := by
      intro hc; rw [h43, v43, if_pos hc] at h; simp at h
    refine fw_mono (fw_ops [.zero 43] rfl (by simp) s7) ?_ (by simp)
    rintro s8 rfl
    refine ⟨hF6.trans (hf7.trans ⟨fun j hj => ?_, rfl, rfl⟩), ?_⟩
    · have : j ≠ 43 := fun e => hj (by subst e; unfold ScD; decide)
      simp [applyAll_cons, Op.apply, this]
    · simp [applyAll_cons, Op.apply, hf]
  rintro s8 ⟨hf8, h8⟩
  refine fw_mono (fw_ops [.zero 44, .zero 45, .zero 46, .zero 47, .zero 48] rfl (by simp) s8) ?_
    (by simp only [List.length_cons, List.length_nil]; omega)
  rintro s9 rfl
  refine ⟨hf8.trans ⟨fun j hj => ?_, rfl, rfl⟩, ?_, ?_⟩
  · have h1 : j ≠ 44 := fun e => hj (by subst e; unfold ScD; decide)
    have h2 : j ≠ 45 := fun e => hj (by subst e; unfold ScD; decide)
    have h3 : j ≠ 46 := fun e => hj (by subst e; unfold ScD; decide)
    have h4 : j ≠ 47 := fun e => hj (by subst e; unfold ScD; decide)
    have h5 : j ≠ 48 := fun e => hj (by subst e; unfold ScD; decide)
    simp [applyAll_cons, Op.apply, h1, h2, h3, h4, h5]
  · simp [applyAll_cons, Op.apply, h8, hF, and_assoc]
  · intro j h1 h2
    by_cases h3 : j = 43
    · subst h3
      simp [applyAll_cons, Op.apply, h8]
      split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · exact Nat.two_pow_pos W
    · have h4 : j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 := by
        rcases j with ⟨v, hv⟩; simp only [Fin.ext_iff] at h3 ⊢; simp at h1 h2 h3 ⊢; omega
      rcases h4 with rfl | rfl | rfl | rfl | rfl <;> simp [applyAll_cons, Op.apply]
theorem dInP_ok (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) :
    Desc (encodeKeys n b keys) (Wof n b) (Sof n) (InvC n b) dInP
      (fun st => st.w 41 < (prmOf n b).vc.size 0)
      (fun st st' => st'.w 43 = ∑ s ∈ Finset.range ((prmOf n b).vc.lanes 0 (st.w 41)),
        ((prmOf n b).iv keys (st.w 41) s).toNat * 2 ^ s) (cDof n b) := by
  refine wrap_desc (cb := (8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 300) *
    opCost (Wof n b) (Sof n)) ?_ ?_ ?_
  · refine le_trans ?_ (lN_cost n b)
    have e : (8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 400) * opCost (Wof n b) (Sof n) =
      (8 * (prmOf n b).lN + 8 * Nat.log 2 (Wof n b) + 300) * opCost (Wof n b) (Sof n) +
        100 * opCost (Wof n b) (Sof n) := by ring
    omega
  · intro st s s' h hs
    rw [h 43 (by decide) (by decide)]
    exact hs
  · intro st hI hpre _
    refine fw_mono (dInB_fw keys hk st hI hpre) ?_ le_rfl
    rintro s ⟨hf, h43, hbd⟩
    refine ⟨hf, ?_, hbd⟩
    rw [h43, iv_sum]
    rfl
end RC
end CS494S
end


