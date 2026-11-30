-- Prove2me | Definitions.hex_07.hex_69.Def_CS494X_P1b
-- name    : CS494X_P1b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:27:32.474239+00:00
-- url     : https://prove2.me/theorems/076926c8-a227-552f-a368-cec09ab981f0
-- title:
--   Catalytic sorting machine library, part P1b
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

import Definitions.hex_59.hex_73.Def_CS494X_S2
import Definitions.hex_1b.hex_ed.Def_CS494X_R2b

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting CS494S.Sort
def prmOf (n b : ℕ) : Prm := ⟨n, b, Wof n b, c0of n, Kof n, lqof n b, lxof n b⟩
def Sof (n : ℕ) : ℕ := 19 * 4 ^ Kof n + 10
def baseOf (n b : ℕ) : ℕ := n * b
def capC (n b : ℕ) : ℕ :=
  let p := prmOf n b
  baseOf n b + evalSpace p.W p.depth p.LS p.HP p.kap
def cDof (n b : ℕ) : ℕ :=
  10 ^ 5 * (Kof n + 1) ^ 2 * (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) * opCost (Wof n b) (Sof n)
def cSetupC (n b : ℕ) : ℕ :=
  10 ^ 5 * (Wof n b + 1) * (Kof n + 1) * (Nat.log 2 n + 5) * opCost (Wof n b) (Sof n)
def vecMask : ℕ := ∑ kd ∈ Finset.range 32, (isVec kd).toNat * 2 ^ kd
structure InvC (n b : ℕ) (st : St) : Prop where
  ok : (prmOf n b).Ok
  creg : ¬ regL n (Wof n b)
  n_pos : 0 < n
  b_pos : 0 < b
  dlen : st.dirty.length = capC n b
  w0 : st.w 0 = Lof n b
  w1 : st.w 1 = n
  w2 : st.w 2 = b
  w3 : st.w 3 = 3 * Lof n b + 1
  w5 : st.w 5 = Wof n b
  w6 : st.w 6 = Nat.log 2 (Wof n b)
  w7 : st.w 7 = Kof n
  w8 : st.w 8 = c0of n
  w9 : st.w 9 = lqof n b
  w10 : st.w 10 = lxof n b
  w11 : st.w 11 = (prmOf n b).g
  w12 : st.w 12 = (prmOf n b).Q
  w13 : st.w 13 = (prmOf n b).X
  w14 : st.w 14 = (prmOf n b).lN
  w15 : st.w 15 = (prmOf n b).MW
  w16 : st.w 16 = (prmOf n b).depth
  w17 : st.w 17 = (prmOf n b).LS
  w18 : st.w 18 = (prmOf n b).HP
  w19 : st.w 19 = (prmOf n b).kap
  w20 : st.w 20 = baseOf n b
  w21 : st.w 21 = (prmOf n b).sz
  w22 : st.w 22 = (prmOf n b).HPL
  wrB : ∀ r : Fin 7, st.w (⟨23 + r.val, by omega⟩ : Wd) = (prmOf n b).rB (r.val + 1)
  w30 : st.w 30 = 19 * 4 ^ Kof n
  w31 : st.w 31 = 2 * Kof n
  w32 : st.w 32 = vecMask
  w33 : st.w 33 = (prmOf n b).N
  w34 : st.w 34 = (prmOf n b).P
  w35 : st.w 35 = 4 ^ Kof n
theorem InvC.stable (n b : ℕ) (st st' : St) (h : ∀ i : Wd, i.val < 40 → st'.w i = st.w i)
    (hl : st'.dirty.length = st.dirty.length) (hI : InvC n b st) : InvC n b st' := by
  have e : ∀ i : Wd, i.val < 40 → st'.w i = st.w i := h
  exact ⟨hI.ok,
    hI.creg,
    hI.n_pos,
    hI.b_pos,
    hl.trans hI.dlen,
    (e 0 (by decide)).trans hI.w0,
    (e 1 (by decide)).trans hI.w1,
    (e 2 (by decide)).trans hI.w2,
    (e 3 (by decide)).trans hI.w3,
    (e 5 (by decide)).trans hI.w5,
    (e 6 (by decide)).trans hI.w6,
    (e 7 (by decide)).trans hI.w7,
    (e 8 (by decide)).trans hI.w8,
    (e 9 (by decide)).trans hI.w9,
    (e 10 (by decide)).trans hI.w10,
    (e 11 (by decide)).trans hI.w11,
    (e 12 (by decide)).trans hI.w12,
    (e 13 (by decide)).trans hI.w13,
    (e 14 (by decide)).trans hI.w14,
    (e 15 (by decide)).trans hI.w15,
    (e 16 (by decide)).trans hI.w16,
    (e 17 (by decide)).trans hI.w17,
    (e 18 (by decide)).trans hI.w18,
    (e 19 (by decide)).trans hI.w19,
    (e 20 (by decide)).trans hI.w20,
    (e 21 (by decide)).trans hI.w21,
    (e 22 (by decide)).trans hI.w22,
    fun r => (e _ (by simp; omega)).trans (hI.wrB r),
    (e 30 (by decide)).trans hI.w30,
    (e 31 (by decide)).trans hI.w31,
    (e 32 (by decide)).trans hI.w32,
    (e 33 (by decide)).trans hI.w33,
    (e 34 (by decide)).trans hI.w34,
    (e 35 (by decide)).trans hI.w35⟩
end CS494S
end

section
set_option autoImplicit false
namespace CS494S.PN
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
end CS494S.PN
end

section
set_option autoImplicit false
namespace CS494S.PN
open CS494S.Sort
theorem log_add_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    Nat.log 2 (n + b) ≤ Nat.log 2 n + Nat.log 2 b + 1 := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have h3 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 n + Nat.log 2 b + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (Nat.log 2 b + 1) ≤ 2 ^ (Nat.log 2 n + Nat.log 2 b + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : n + b < 2 ^ (Nat.log 2 n + Nat.log 2 b + 1 + 1) := by rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h5
  omega
theorem pow3_aux (k : ℕ) : (k + 2) ^ 3 ≤ 64 * 2 ^ k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> norm_num
  · induction k, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ 2 k]
      have : (k + 1 + 2) ^ 3 ≤ 2 * (k + 2) ^ 3 := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        ring_nf; nlinarith [sq_nonneg m]
      omega
theorem v3_le (b : ℕ) (hb : 0 < b) : (Nat.log 2 b + 2) ^ 3 ≤ 64 * b := by
  have := pow3_aux (Nat.log 2 b)
  have := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
  omega
abbrev uu (n : ℕ) : ℕ := Nat.log 2 n + 2
theorem W1_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    Wof n b + 1 ≤ 17 * (uu n * (Nat.log 2 b + 2)) := by
  have h := log_add_le n b hn hb
  unfold Wof Lof
  nlinarith
theorem Wcube (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    (Wof n b + 1) ^ 3 ≤ 314432 * uu n ^ 3 * b := by
  have h1 := W1_le n b hn hb
  have h2 := v3_le b hb
  calc (Wof n b + 1) ^ 3 ≤ (17 * (uu n * (Nat.log 2 b + 2))) ^ 3 := Nat.pow_le_pow_left h1 3
    _ = 4913 * uu n ^ 3 * (Nat.log 2 b + 2) ^ 3 := by ring
    _ ≤ 4913 * uu n ^ 3 * (64 * b) := Nat.mul_le_mul_left _ h2
    _ = 314432 * uu n ^ 3 * b := by ring
theorem W_ge (n b : ℕ) : 16 ≤ Wof n b := by unfold Wof Lof; omega
theorem lam_pos (n b : ℕ) (hn : 0 < n) (hb : 0 < b) : 1 ≤ Nat.log 2 (n * b + 1) := by
  have : 2 ≤ n * b + 1 := by nlinarith
  exact Nat.log_pos (by norm_num) this
theorem W_le_lam (n b : ℕ) (hn : 0 < n) (hb : 0 < b) : Wof n b ≤ 32 * Nat.log 2 (n * b + 1) := by
  have h1 : n + b ≤ n * b + 1 := by nlinarith
  have h2 := Nat.log_mono_right (b := 2) h1
  have h3 := lam_pos n b hn hb
  unfold Wof Lof; omega
theorem logW_le_W (W : ℕ) : Nat.log 2 W ≤ W := Nat.log_le_self 2 W
theorem logW_regC (n b : ℕ) (hn : 0 < n) (hreg : ¬ regL n (Wof n b)) :
    Nat.log 2 (Wof n b) + 1 ≤ 3 * uu n := by
  unfold regL at hreg
  push Not at hreg
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n + 1 < 2 ^ (Nat.log 2 n + 2) := by rw [pow_succ]; omega
  have h3 : Nat.log 2 (n + 1) < Nat.log 2 n + 2 := Nat.log_lt_of_lt_pow (by omega) h2
  have h4 : Nat.log 2 n + 3 ≤ 2 ^ (Nat.log 2 n + 2) := by
    have := Nat.lt_two_pow_self (n := Nat.log 2 n + 2); omega
  have h5 : Wof n b < 2 ^ (2 * Nat.log 2 n + 5) := by
    have e : 2 ^ (2 * Nat.log 2 n + 5) = 4 * 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 2) := by
      rw [show 2 * Nat.log 2 n + 5 = 2 + (Nat.log 2 n + 1) + (Nat.log 2 n + 2) by ring,
        pow_add, pow_add]; norm_num
    rw [e]
    calc Wof n b < 3 * (n + 1) * (Nat.log 2 (n + 1) + 2) := hreg
      _ ≤ 4 * (n + 1) * (Nat.log 2 (n + 1) + 2) := by gcongr; norm_num
      _ ≤ 4 * 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 2) := by
        gcongr
        · omega
        · omega
  have := Nat.log_lt_of_lt_pow (by have := W_ge n b; omega) h5
  show _ ≤ 3 * (Nat.log 2 n + 2)
  omega
theorem kap_le (W : ℕ) : max 2 (Nat.log 2 W + 1) ≤ Nat.log 2 W + 2 := by omega
end CS494S.PN
end

section
set_option autoImplicit false
namespace CS494S.PN
theorem key1 (X Q2 W S g b U : ℕ) (hX : X ≤ Q2 + 2 * W) (hQ : Q2 * W ≤ 4 * (b + 1) + W)
    (hW : 1 ≤ W) (hg : 1 ≤ g) (hb : 1 ≤ b) (hU : (W + 1) ^ 3 ≤ 314432 * U * b) :
    (256 * X + 64 * Q2 + 64 * W * W + 256 * g + 1) * (W + S + 2) ≤
      4 * 10 ^ 8 * ((S + 3) * g * U * b) := by
  set A := S + 3 with hA
  set M := W + S + 2 with hM
  set Y := (W + 1) ^ 3 with hY
  have hMA : M ≤ W * A := by rw [hM, hA]; nlinarith
  have hMA1 : M ≤ (W + 1) * A := by rw [hM, hA]; nlinarith
  have hWY : W + 1 ≤ Y := by rw [hY]; nlinarith [Nat.one_le_pow 2 (W + 1) (by omega)]
  have hW2Y : (W + 1) ^ 2 * (W + 1) = Y := by rw [hY]; ring
  have h3 : 256 * X + 64 * Q2 + 64 * W * W + 256 * g + 1 ≤
      320 * Q2 + 577 * (W + 1) ^ 2 + 256 * g := by nlinarith
  have hQM : Q2 * M ≤ (8 * b + W) * A := by
    calc Q2 * M ≤ Q2 * (W * A) := Nat.mul_le_mul_left _ hMA
      _ = (Q2 * W) * A := by ring
      _ ≤ (4 * (b + 1) + W) * A := Nat.mul_le_mul_right _ hQ
      _ ≤ (8 * b + W) * A := Nat.mul_le_mul_right _ (by omega)
  have hWM : (W + 1) ^ 2 * M ≤ Y * A := by
    calc (W + 1) ^ 2 * M ≤ (W + 1) ^ 2 * ((W + 1) * A) := Nat.mul_le_mul_left _ hMA1
      _ = Y * A := by rw [← hW2Y]; ring
  have hgM : g * M ≤ g * (Y * A) := by
    calc g * M ≤ g * ((W + 1) * A) := Nat.mul_le_mul_left _ hMA1
      _ ≤ g * (Y * A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hWY)
  have hU1 : 1 ≤ U := by
    by_contra h
    have : U = 0 := by omega
    rw [this] at hU
    have : 1 ≤ (W + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  calc (256 * X + 64 * Q2 + 64 * W * W + 256 * g + 1) * M
      ≤ (320 * Q2 + 577 * (W + 1) ^ 2 + 256 * g) * M := Nat.mul_le_mul_right _ h3
    _ = 320 * (Q2 * M) + 577 * ((W + 1) ^ 2 * M) + 256 * (g * M) := by ring
    _ ≤ 320 * ((8 * b + W) * A) + 577 * (Y * A) + 256 * (g * (Y * A)) := by gcongr
    _ ≤ A * (g * (2560 * b + 1153 * Y)) := by
        have hgY : Y ≤ g * Y := Nat.le_mul_of_pos_left _ (by omega)
        have hgb : b ≤ g * b := Nat.le_mul_of_pos_left _ (by omega)
        have e1 : 320 * ((8 * b + W) * A) + 577 * (Y * A) + 256 * (g * (Y * A)) =
            A * (2560 * b + 320 * W + 577 * Y + 256 * (g * Y)) := by ring
        rw [e1]
        apply Nat.mul_le_mul_left
        have : g * (2560 * b + 1153 * Y) = 2560 * (g * b) + 1153 * (g * Y) := by ring
        rw [this]
        omega
    _ ≤ A * (g * (2560 * (U * b) + 1153 * (314432 * U * b))) := by
        gcongr
        · exact Nat.le_mul_of_pos_left _ (by omega)
    _ = 362542656 * (A * g * U * b) := by ring
    _ ≤ 4 * 10 ^ 8 * (A * g * U * b) := Nat.mul_le_mul_right _ (by norm_num)
theorem evalAbs (W S D κ E K T lW N g X Q2 u b n F : ℕ)
    (hE : E + 1 ≤ N * g * (256 * X + 64 * Q2 + 64 * W * W + 256 * g + 1))
    (hX : X ≤ Q2 + 2 * W) (hQ : Q2 * W ≤ 4 * (b + 1) + W) (hW : 1 ≤ W) (hg : 1 ≤ g)
    (hb : 1 ≤ b) (hU : (W + 1) ^ 3 ≤ 314432 * u ^ 3 * b) (hK : K + 1 ≤ u) (hT : T ≤ 9 * u)
    (hk : (κ + 1) * (lW + 1) ^ 2 ≤ 36 * u ^ 3) (hD : D + 1 ≤ 21 * u) (hS : S + 3 ≤ 32 * u)
    (hF : 2 ^ (D + 2) * N * (g * g) * u ^ 9 ≤ n * F) :
    10 ^ 6 * 2 ^ (D + 2) * (D + 1) * (E + 1) *
        (10 ^ 5 * (K + 1) ^ 2 * T * (5000 * (W + S + 2)) +
          (κ + 1) * (lW + 1) ^ 2 * (5000 * (W + S + 2)))
      ≤ 2 * 10 ^ 27 * b * (n * F) := by
  have hT1 := key1 X Q2 W S g b (u ^ 3) hX hQ hW hg hb hU
  have hu : 1 ≤ u := by omega
  have h1 : (E + 1) * (W + S + 2) ≤ N * g * (4 * 10 ^ 8 * ((32 * u) * g * u ^ 3 * b)) := by
    calc (E + 1) * (W + S + 2)
        ≤ N * g * (256 * X + 64 * Q2 + 64 * W * W + 256 * g + 1) * (W + S + 2) :=
          Nat.mul_le_mul_right _ hE
      _ = N * g * ((256 * X + 64 * Q2 + 64 * W * W + 256 * g + 1) * (W + S + 2)) := by ring
      _ ≤ N * g * (4 * 10 ^ 8 * ((S + 3) * g * u ^ 3 * b)) := Nat.mul_le_mul_left _ hT1
      _ ≤ N * g * (4 * 10 ^ 8 * ((32 * u) * g * u ^ 3 * b)) := by gcongr
  have h2 : 10 ^ 5 * (K + 1) ^ 2 * T + (κ + 1) * (lW + 1) ^ 2 ≤ 900036 * u ^ 4 := by
    have a1 : (K + 1) ^ 2 * T ≤ u ^ 2 * (9 * u) := Nat.mul_le_mul (Nat.pow_le_pow_left hK 2) hT
    have a2 : u ^ 2 * (9 * u) = 9 * u ^ 3 := by ring
    have a3 : u ^ 3 ≤ u ^ 4 := Nat.pow_le_pow_right hu (by norm_num)
    have a4 : 10 ^ 5 * (K + 1) ^ 2 * T = 10 ^ 5 * ((K + 1) ^ 2 * T) := by ring
    omega
  calc 10 ^ 6 * 2 ^ (D + 2) * (D + 1) * (E + 1) *
        (10 ^ 5 * (K + 1) ^ 2 * T * (5000 * (W + S + 2)) +
          (κ + 1) * (lW + 1) ^ 2 * (5000 * (W + S + 2)))
      = 10 ^ 6 * 2 ^ (D + 2) * (D + 1) * 5000 * ((E + 1) * (W + S + 2)) *
          (10 ^ 5 * (K + 1) ^ 2 * T + (κ + 1) * (lW + 1) ^ 2) := by ring
    _ ≤ 10 ^ 6 * 2 ^ (D + 2) * (21 * u) * 5000 *
          (N * g * (4 * 10 ^ 8 * ((32 * u) * g * u ^ 3 * b))) * (900036 * u ^ 4) := by
        gcongr
    _ = (10 ^ 6 * 21 * 5000 * (4 * 10 ^ 8) * 32 * 900036) * b *
          (2 ^ (D + 2) * N * (g * g) * u ^ 9) := by ring
    _ ≤ (10 ^ 6 * 21 * 5000 * (4 * 10 ^ 8) * 32 * 900036) * b * (n * F) := by gcongr
    _ ≤ 2 * 10 ^ 27 * b * (n * F) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
theorem commonAbs (W L S u b : ℕ) (hWL : W = 16 * L) (hL : 1 ≤ L) (hb : 1 ≤ b)
    (hU : (W + 1) ^ 3 ≤ 314432 * u ^ 3 * b) (hS : S + 3 ≤ 32 * u) :
    10000 * (16 * L + 2) ^ 3 + 100 * (5000 * (W + S + 2)) * (L + 4) +
        1000 * (5000 * (W + S + 2)) * (W + 1) + 1000 ≤ 10 ^ 14 * (u ^ 4 * b) := by
  have hu : 1 ≤ u := by omega
  have e1 : (16 * L + 2) ^ 3 ≤ 8 * (W + 1) ^ 3 := by
    calc (16 * L + 2) ^ 3 ≤ (2 * (W + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (W + 1) ^ 3 := by ring
  have hM : W + S + 2 ≤ (W + 1) * (S + 3) := by nlinarith
  have hWW : (W + S + 2) * (W + 1) ≤ (W + 1) ^ 3 * (S + 3) := by
    calc (W + S + 2) * (W + 1) ≤ (W + 1) * (S + 3) * (W + 1) := Nat.mul_le_mul_right _ hM
      _ = (W + 1) ^ 2 * (S + 3) := by ring
      _ ≤ (W + 1) ^ 3 * (S + 3) := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hL4 : L + 4 ≤ W + 1 := by omega
  have hY : (W + 1) ^ 3 * (S + 3) ≤ 314432 * u ^ 3 * b * (32 * u) := Nat.mul_le_mul hU hS
  have hu3 : u ^ 3 * b ≤ u ^ 4 * b :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hu (by norm_num))
  have hu4 : 1 ≤ u ^ 4 := Nat.one_le_pow _ _ hu
  have hb4 : b ≤ u ^ 4 * b := Nat.le_mul_of_pos_left _ hu4
  have hA : (W + S + 2) * (L + 4) ≤ (W + S + 2) * (W + 1) := Nat.mul_le_mul_left _ hL4
  have e2 : 314432 * u ^ 3 * b * (32 * u) = 10061824 * (u ^ 4 * b) := by ring
  rw [e2] at hY
  have e3 : 100 * (5000 * (W + S + 2)) * (L + 4) = 500000 * ((W + S + 2) * (L + 4)) := by ring
  have e4 : 1000 * (5000 * (W + S + 2)) * (W + 1) = 5000000 * ((W + S + 2) * (W + 1)) := by
    ring
  rw [e3, e4]
  have : 10000 * (16 * L + 2) ^ 3 ≤ 80000 * (314432 * u ^ 3 * b) := by
    have := Nat.mul_le_mul_left 10000 (le_trans e1 (Nat.mul_le_mul_left 8 hU)); omega
  have e5 : 314432 * u ^ 3 * b = 314432 * (u ^ 3 * b) := by ring
  rw [e5] at this
  omega
theorem costLAbs (W S n l u b : ℕ) (hW : 1 ≤ W) (hb : 1 ≤ b) (hn : 1 ≤ n) (hl : l + 3 ≤ 2 * u)
    (hU : (W + 1) ^ 3 ≤ 314432 * u ^ 3 * b) (hS : S + 3 ≤ 32 * u) :
    1000 * (n + 1) * (l + 3) * (b / W + W + 2) * (5000 * (W + S + 2)) ≤
      10 ^ 15 * b * (n * u ^ 5) := by
  have hM : W + S + 2 ≤ W * (S + 3) := by nlinarith
  have hM1 : W + S + 2 ≤ (W + 1) * (S + 3) := by nlinarith
  have h1 : (b / W) * (W + S + 2) ≤ b * (S + 3) := by
    calc (b / W) * (W + S + 2) ≤ (b / W) * (W * (S + 3)) := Nat.mul_le_mul_left _ hM
      _ = (b / W * W) * (S + 3) := by ring
      _ ≤ b * (S + 3) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self b W)
  have h2 : (W + 2) * (W + S + 2) ≤ 2 * ((W + 1) ^ 3 * (S + 3)) := by
    calc (W + 2) * (W + S + 2) ≤ (2 * (W + 1)) * ((W + 1) * (S + 3)) :=
          Nat.mul_le_mul (show W + 2 ≤ 2 * (W + 1) by omega) hM1
      _ = 2 * ((W + 1) ^ 2 * (S + 3)) := by ring
      _ ≤ 2 * ((W + 1) ^ 3 * (S + 3)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num)))
  have h3 : (b / W + W + 2) * (W + S + 2) ≤ (S + 3) * (b + 2 * (W + 1) ^ 3) := by
    have : (b / W + W + 2) * (W + S + 2) = (b / W) * (W + S + 2) + (W + 2) * (W + S + 2) := by
      ring
    rw [this]
    have : (S + 3) * (b + 2 * (W + 1) ^ 3) = b * (S + 3) + 2 * ((W + 1) ^ 3 * (S + 3)) := by ring
    rw [this]; omega
  have hu : 1 ≤ u := by omega
  have h4 : b + 2 * (W + 1) ^ 3 ≤ 628865 * (u ^ 3 * b) := by
    have : b ≤ u ^ 3 * b := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hu)
    have e : 314432 * u ^ 3 * b = 314432 * (u ^ 3 * b) := by ring
    omega
  calc 1000 * (n + 1) * (l + 3) * (b / W + W + 2) * (5000 * (W + S + 2))
      = 5000000 * (n + 1) * (l + 3) * ((b / W + W + 2) * (W + S + 2)) := by ring
    _ ≤ 5000000 * (2 * n) * (2 * u) * ((32 * u) * (628865 * (u ^ 3 * b))) := by
        have h5 : (b / W + W + 2) * (W + S + 2) ≤ (32 * u) * (628865 * (u ^ 3 * b)) :=
          h3.trans (Nat.mul_le_mul hS h4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) h5
    _ = (5000000 * 2 * 2 * 32 * 628865) * b * (n * u ^ 5) := by ring
    _ ≤ 10 ^ 15 * b * (n * u ^ 5) := by gcongr; norm_num
theorem setupAbs (W S K l u b : ℕ) (hK : K + 1 ≤ u) (hl : l + 5 ≤ 3 * u)
    (hU : (W + 1) ^ 3 ≤ 314432 * u ^ 3 * b) (hS : S + 3 ≤ 32 * u) :
    10 ^ 5 * (W + 1) * (K + 1) * (l + 5) * (5000 * (W + S + 2)) ≤ 10 ^ 17 * (u ^ 6 * b) := by
  have hM1 : W + S + 2 ≤ (W + 1) * (S + 3) := by nlinarith
  have h1 : (W + 1) * (W + S + 2) ≤ (W + 1) ^ 3 * (S + 3) := by
    calc (W + 1) * (W + S + 2) ≤ (W + 1) * ((W + 1) * (S + 3)) := Nat.mul_le_mul_left _ hM1
      _ = (W + 1) ^ 2 * (S + 3) := by ring
      _ ≤ (W + 1) ^ 3 * (S + 3) := by
        gcongr
        · omega
        · norm_num
  calc 10 ^ 5 * (W + 1) * (K + 1) * (l + 5) * (5000 * (W + S + 2))
      = 5 * 10 ^ 8 * (K + 1) * (l + 5) * ((W + 1) * (W + S + 2)) := by ring
    _ ≤ 5 * 10 ^ 8 * u * (3 * u) * ((314432 * u ^ 3 * b) * (32 * u)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hl)
          (h1.trans (Nat.mul_le_mul hU hS))
    _ = (5 * 10 ^ 8 * 3 * 314432 * 32) * (u ^ 6 * b) := by ring
    _ ≤ 10 ^ 17 * (u ^ 6 * b) := by gcongr; norm_num
end CS494S.PN
end


