-- Prove2me | Definitions.hex_3f.hex_6d.Def_V2T65k_LogsqAbel
-- name    : V2T65k_LogsqAbel
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T08:45:29.311154+00:00
-- url     : https://prove2.me/theorems/3f6d9433-fc37-5a42-bf95-fb522bfa5f4b
-- title:
--   V2T65k_LogsqAbel
-- statement:
--   Abel summation for (2.19): sieve-range bound and real-form transfer.

import Mathlib
import Definitions.hex_e2.hex_8e.Def_TernaryGoldbach_PlattGRH
import Definitions.hex_04.hex_cd.Def_V2T61b_PsiSieveMain

open Finset

/-! ### numerical facts about `exp` and `log` -/
/-!
# Small numerical facts about `exp` and `log` (copies of the `MajorArcs.Cor713` helpers, to keep the
`Explicit/` zero-free-region files independent of `MajorArcs`)
-/

namespace TernaryGoldbach.Explicit

theorem exp_ge_taylor' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n

theorem exp_nat_ge' (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

theorem exp_split_ge' (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (2.7182818283 : ℝ) ^ k * ∑ i ∈ Finset.range n, u ^ i / i.factorial ≤ Real.exp (k + u) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp_nat_ge' k) (exp_ge_taylor' hu n) (Finset.sum_nonneg fun i _ => by positivity)
    (Real.exp_pos _).le

theorem log_le_of_le_exp'' {x c : ℝ} (hx : 0 < x) (h : x ≤ Real.exp c) : Real.log x ≤ c :=
  (Real.log_le_iff_le_exp hx).2 h

theorem log9201_le' : Real.log 9201 ≤ 9.2 := by
  refine log_le_of_le_exp'' (by norm_num) ?_
  have h := exp_split_ge' 9 (u := 0.2) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem neg_log0355_le' : -Real.log 0.355 ≤ 1.0357 := by
  rw [← Real.log_inv]
  refine log_le_of_le_exp'' (by norm_num) ?_
  have h := exp_split_ge' 1 (u := 0.0357) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log22_le' : Real.log 22 ≤ 3.0911 := by
  refine log_le_of_le_exp'' (by norm_num) ?_
  have h := exp_split_ge' 3 (u := 0.0911) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log1375_le' : Real.log 13.75 ≤ 2.6211 := by
  refine log_le_of_le_exp'' (by norm_num) ?_
  have h := exp_split_ge' 2 (u := 0.6211) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

end TernaryGoldbach.Explicit

namespace TernaryGoldbach.Prelim

/-! ### `θ`, Abel summation and (2.19) on the sieve range -/
noncomputable def thetaN (n : ℕ) : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p


theorem thetaN_succ' (n : ℕ) :
    thetaN (n + 1) = thetaN n + (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0) := by
  rw [thetaN, thetaN, sum_filter, sum_filter, sum_Icc_succ_top (by omega)]

/-- Abel summation against `θ`. -/
theorem abel_theta (w : ℕ → ℝ) (M N : ℕ) (hMN : M < N) :
    ∑ n ∈ Ioc M N, (if n.Prime then Real.log (n : ℝ) else 0) * w n =
      thetaN N * w N - thetaN M * w (M + 1) + ∑ n ∈ Ioo M N, thetaN n * (w n - w (n + 1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge M N with h | h
    · rw [Finset.sum_Ioc_succ_top (by omega), ih h, thetaN_succ',
        show Ioo M (N + 1) = insert N (Ioo M N) by ext x; simp; omega,
        sum_insert (by simp)]
      ring
    · have hN : N = M := by omega
      subst hN
      rw [show Ioc N (N + 1) = {N + 1} by ext x; simp only [mem_Ioc, mem_singleton]; omega,
        show Ioo N (N + 1) = ∅ by ext x; simp only [mem_Ioo, Finset.notMem_empty, iff_false]; omega,
        sum_singleton, sum_empty, thetaN_succ']
      ring


theorem log_le_sqrt_40000 {N : ℝ} (hN : 40000 ≤ N) : Real.log N ≤ 0.0535 * √N := by
  have he2 : Real.exp 2 ≤ (40000 : ℝ) := by
    have := Real.exp_one_lt_d9
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]; nlinarith [Real.exp_pos 1]
  have hanti := Real.log_div_sqrt_antitoneOn (a := (40000 : ℝ)) (b := N)
    (Set.mem_Ici.2 he2) (Set.mem_Ici.2 (he2.trans hN)) hN
  have h107 : Real.log (40000 : ℝ) ≤ 10.7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e : Real.exp 10.7 = Real.exp 1 ^ 10 * Real.exp 0.7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.quadratic_le_exp_of_nonneg (x := 0.7) (by norm_num)
    have h3 : (2.7182818283 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1.le 10
    rw [e]
    calc (40000 : ℝ) ≤ 2.7182818283 ^ 10 * (1 + 0.7 + 0.7 ^ 2 / 2) := by norm_num
      _ ≤ Real.exp 1 ^ 10 * Real.exp 0.7 := mul_le_mul h3 h2 (by norm_num) (by positivity)
  have hs : √(40000 : ℝ) = 200 := by
    rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsN : 0 < √N := Real.sqrt_pos.2 (by linarith)
  simp only at hanti
  rw [hs, div_le_div_iff₀ hsN (by norm_num)] at hanti
  nlinarith

/-- `log N ≤ λ √N` for `N ≥ N₀ ≥ 40000` if it holds at `N₀` (`log x/√x` decreases for `x ≥ e²`). -/

theorem log_le_lam_sqrt {N₀ N lam : ℝ} (h0 : 40000 ≤ N₀) (h : N₀ ≤ N)
    (hl : Real.log N₀ ≤ lam * √N₀) : Real.log N ≤ lam * √N := by
  have he2 : Real.exp 2 ≤ N₀ := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hanti := Real.log_div_sqrt_antitoneOn (Set.mem_Ici.2 he2) (Set.mem_Ici.2 (he2.trans h)) h
  simp only at hanti
  have hs0 : 0 < √N₀ := Real.sqrt_pos.2 (by linarith)
  have hsN : 0 < √N := Real.sqrt_pos.2 (by linarith)
  rw [div_le_div_iff₀ hsN hs0] at hanti
  have : Real.log N₀ * √N ≤ lam * √N₀ * √N := mul_le_mul_of_nonneg_right hl hsN.le
  nlinarith


theorem log_2e6_le : Real.log 2000000 ≤ 14.51 := by
  refine TernaryGoldbach.Explicit.log_le_of_le_exp'' (by norm_num) ?_
  have h := TernaryGoldbach.Explicit.exp_split_ge' 14 (u := 0.51) (by norm_num) 8
  have e : ((14 : ℕ) : ℝ) + 0.51 = 14.51 := by norm_num
  rw [e] at h; refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]


theorem sqrt_ge_of_sq {x a : ℝ} (_ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ √x := Real.le_sqrt_of_sq_le h

set_option maxHeartbeats 1600000 in
/-- **Abel summation for (2.19)** on `(N/2, N]`, `N ≥ 2·10⁶`. From `θ(N) ≤ N + A√N`,
`θ(n) ≥ n − B√n` on `[N/2, N)`, `log N ≤ λ√N`, `ℓ₀ ≤ log N` and the numerical condition `hnum`
(`m ≤ 1 − B/r₀ − 1/r₀²` with `r₀² ≤ N/2` bounds `(n − B√n)/(n+1)` below):
`∑_{N/2 < p ≤ N} (log p)² ≤ (ν/2) N log N`. -/

theorem logsq_abel {N : ℕ} (h1 : 2000000 ≤ N) {A B m lam nu r0 l0 : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr0 : 0 < r0) (hr0N : r0 ^ 2 ≤ (N : ℝ) / 2) (hm0 : 0 ≤ m)
    (hm : m ≤ 1 - B / r0 - 1 / r0 ^ 2) (hnu : 1 ≤ nu) (hl00 : 0 ≤ l0)
    (hθN : thetaN N ≤ N + A * √(N : ℝ))
    (hθ : ∀ n : ℕ, N / 2 ≤ n → n < N → (n : ℝ) - B * √(n : ℝ) ≤ thetaN n)
    (hlam : Real.log N ≤ lam * √(N : ℝ)) (hl0 : l0 ≤ Real.log N)
    (hnum : (A + 0.70711 * B) * lam + (0.6931471808 - m) / 2 + 2.5e-5 ≤ (nu - 1) / 2 * l0) :
    ∑ p ∈ (Ioc (N / 2) N).filter Nat.Prime, Real.log p ^ 2 ≤ nu / 2 * N * Real.log N := by
  set a := N / 2 with ha
  have haN : a < N := by omega
  have hNr : (2000000 : ℝ) ≤ N := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < N := by linarith
  have har1 : (a : ℝ) ≤ N / 2 := by
    have : 2 * a ≤ N := by omega
    have : (2 : ℝ) * a ≤ N := by exact_mod_cast this
    linarith
  have har2 : ((N : ℝ) - 1) / 2 ≤ a := by
    have : N ≤ 2 * a + 1 := by omega
    have : (N : ℝ) ≤ 2 * a + 1 := by exact_mod_cast this
    linarith
  have hS : ∑ p ∈ (Ioc a N).filter Nat.Prime, Real.log p ^ 2 =
      ∑ n ∈ Ioc a N, (if n.Prime then Real.log (n : ℝ) else 0) * Real.log n := by
    rw [sum_filter]; refine sum_congr rfl fun n _ => ?_; split_ifs <;> ring
  rw [hS, abel_theta (fun n => Real.log n) a N haN]
  -- logarithms and square roots
  set L := Real.log N with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have ha1r : ((a + 1 : ℕ) : ℝ) = a + 1 := by push_cast; ring
  have hLa1le : Real.log ((a + 1 : ℕ) : ℝ) ≤ L := by
    rw [ha1r]; exact Real.log_le_log (by positivity) (by
      have : a + 1 ≤ N := by omega
      exact_mod_cast this)
  have hLa1ge : L - Real.log 2 ≤ Real.log ((a + 1 : ℕ) : ℝ) := by
    have : Real.log ((N : ℝ) / 2) ≤ Real.log ((a + 1 : ℕ) : ℝ) := by
      rw [ha1r]; exact Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_div hN0.ne' (by norm_num)] at this; exact this
  have hlog2 := Real.log_two_lt_d9
  have hLa10 : 0 ≤ Real.log ((a + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  set sN := √(N : ℝ) with hsN
  have hsN2 : sN * sN = N := Real.mul_self_sqrt hN0.le
  have hsN0 : 0 ≤ sN := Real.sqrt_nonneg _
  have hsN1414 : 1414 ≤ sN := Real.le_sqrt_of_sq_le (by linarith)
  have hlsq : L ≤ 0.0535 * sN := log_le_sqrt_40000 (by linarith)
  have hsa : √(a : ℝ) ≤ 0.70711 * sN := by
    rw [show (0.70711 : ℝ) * sN = √(0.70711 ^ 2 * N) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hm1 : m ≤ 1 := by
    have : 0 ≤ B / r0 := div_nonneg hB hr0.le
    have : 0 ≤ 1 / r0 ^ 2 := by positivity
    linarith
  -- the Abel sum
  have hterm : ∀ n ∈ Ioo a N,
      thetaN n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) ≤ -m := by
    intro n hn
    have hn1 : a < n := (mem_Ioo.1 hn).1
    have hn2 : n < N := (mem_Ioo.1 hn).2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hθn := hθ n hn1.le hn2
    have hd : 1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
      have hl := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at hl
      have e : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / (n + 1) := by field_simp; ring
      rw [e] at hl; push_cast; linarith
    set r := √(n : ℝ) with hr
    have hr2 : r * r = n := Real.mul_self_sqrt hn0.le
    have hrr : r0 ≤ r := by
      rw [hr]; apply Real.le_sqrt_of_sq_le
      have : N ≤ 2 * n := by omega
      have : (N : ℝ) ≤ 2 * n := by exact_mod_cast this
      linarith
    have hr0' : 0 < r := lt_of_lt_of_le hr0 hrr
    have hq1 : B * r ≤ B / r0 * (r * r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left hrr (mul_nonneg hB hr0'.le)]
    have hq2 : 1 ≤ 1 / r0 ^ 2 * (r * r) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul hrr hrr hr0.le hr0'.le]
    have hq3 : (B / r0 + 1 / r0 ^ 2) * (r * r) ≤ (1 - m) * (r * r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hmn : m * (n : ℝ) = m * (r * r) := by rw [hr2]
    have hm' : m * ((n : ℝ) + 1) ≤ n - B * r := by nlinarith
    have hprod : ((n : ℝ) - B * r) * (1 / ((n : ℝ) + 1)) ≤
        thetaN n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) :=
      mul_le_mul hθn hd (by positivity) (by nlinarith)
    have hq : m ≤ ((n : ℝ) - B * r) * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; exact hm'
    nlinarith
  have hsum : ∑ n ∈ Ioo a N, thetaN n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) ≤
      -m * ((N : ℝ) - a - 1) := by
    refine (sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
    rw [Nat.card_Ioo, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  -- assemble
  have F1 := mul_le_mul_of_nonneg_right hθN hL0
  have hθa := hθ a le_rfl haN
  have F2 := mul_le_mul_of_nonneg_right hθa hLa10
  have hLl2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have F3 := mul_le_mul har2 hLa1ge (by linarith) (by linarith)
  have F3' := mul_le_mul_of_nonneg_left hlog2.le (by linarith : (0 : ℝ) ≤ ((N : ℝ) - 1) / 2)
  have F4 := mul_le_mul hsa hLa1le hLa10 (by positivity)
  have F4B := mul_le_mul_of_nonneg_left F4 hB
  have F6 : sN * L ≤ lam * N := by
    have := mul_le_mul_of_nonneg_left hlam hsN0
    nlinarith
  have F6' := mul_le_mul_of_nonneg_left F6 (by positivity : (0 : ℝ) ≤ A + 0.70711 * B)
  have F7 : L / 2 + 1 ≤ 2.5e-5 * N := by
    have : sN ≤ N / 1414 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith
  have hma : m * a ≤ m * (N / 2) := mul_le_mul_of_nonneg_left har1 hm0
  have hnumN := mul_le_mul_of_nonneg_left hnum hN0.le
  have hNl : (nu - 1) / 2 * l0 * N ≤ (nu - 1) / 2 * L * N := by
    apply mul_le_mul_of_nonneg_right _ hN0.le
    exact mul_le_mul_of_nonneg_left hl0 (by linarith)
  linarith [F1, F2, F3, F3', F4B, F6', F7, hsum, hsN2, har1, hma, hnumN, hNl]


theorem thetaN_sieve {n : ℕ} (h1 : 1000000 ≤ n) (h2 : n < 50000000) :
    thetaN n ≤ n + 3 * √(n : ℝ) ∧ (n : ℝ) - 5 * √(n : ℝ) ≤ thetaN n := by
  have h := SieveTab.sieve_table (t := (n : ℝ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
  unfold SieveTab.RtT at h
  rw [Nat.floor_natCast] at h
  have e : SmallTab.thS n = thetaN n := rfl
  rw [e] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- **(2.19) for `2·10⁶ ≤ N < 5·10⁷`** (`thetaN_sieve`). -/

theorem logsq_sieve {N : ℕ} (h1 : 2000000 ≤ N) (h2 : N < 50000000) :
    ∑ p ∈ (Ioc (N / 2) N).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * N * Real.log N := by
  have hNr : (2000000 : ℝ) ≤ N := by exact_mod_cast h1
  refine logsq_abel (N := N) h1 (A := 3) (B := 5) (m := 0.994999)
    (lam := 0.01027) (nu := 1) (r0 := 1000) (l0 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num) (by norm_num) le_rfl le_rfl
    (thetaN_sieve (by omega) h2).1
    (fun n hn hn' => (thetaN_sieve (n := n) (by omega) (by omega)).2)
    (log_le_lam_sqrt (N₀ := 2000000) (by norm_num) hNr (by
      have := sqrt_ge_of_sq (x := 2000000) (a := 1414) (by norm_num) (by norm_num)
      have := log_2e6_le
      linarith))
    (Real.log_nonneg (by linarith)) (by norm_num)

/-- **[H, (2.19)]** for integers `N > 2·10¹²`: `logsq_abel` with `A = B = e√N`, where
`e = 1/log³(N/2) + ε_pl ≤ 5.2·10⁻⁵` bounds `|θ(n) − n|/n` on `[N/2, N]` (`theta_explicit`) and
`e log N ≤ 0.01125`. -/

theorem logsq_real {y c : ℝ} (hy : 1 ≤ y) (hc : 0 ≤ c)
    (h : ∑ p ∈ (Ioc (⌊y⌋₊ / 2) ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ c * ⌊y⌋₊ * Real.log ⌊y⌋₊) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ c * y * Real.log y := by
  set N := ⌊y⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hNy : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsub : (Ioc ⌊y / 2⌋₊ N).filter Nat.Prime ⊆ (Ioc (N / 2) N).filter Nat.Prime := by
    apply filter_subset_filter
    apply Ioc_subset_Ioc_left
    apply Nat.le_floor
    have : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
    linarith
  have hmono := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => sq_nonneg (Real.log p))
  have hrhs : c * (N : ℝ) * Real.log N ≤ c * y * Real.log y := by
    have h1 : Real.log N ≤ Real.log y := Real.log_le_log hN0 hNy
    have h2 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have := mul_le_mul hNy h1 h2 (by linarith)
    nlinarith
  linarith

end TernaryGoldbach.Prelim


