-- Prove2me | Definitions.hex_85.hex_b8.Def_M003A2
-- name    : M003A2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T12:55:46.827819+00:00
-- url     : https://prove2.me/theorems/85b840ec-7227-5025-ad9c-9f4c91c25f6c
-- title:
--   RSBounds mobius003 port M003A2
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. RS chain base: M003A2
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_69.hex_90.Def_M003A1
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# `∑ μ(d)/d² = 6/π² = κ`, and numerical bounds for `κ`
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius

theorem hasSum_moebius_div_sq : HasSum (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) κ := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h1 := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h1
  have hL : LSeries (fun n => (μ n : ℂ)) 2 = 6 / (π : ℂ) ^ 2 := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp at h1 ⊢
    linear_combination h1
  have hsum := (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  rw [hL] at hsum
  have hterm : LSeries.term (fun n => (μ n : ℂ)) 2 =
      fun d : ℕ => (((μ d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]
      push_cast
      congr 1
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  unfold LSeriesHasSum at hsum
  rw [hterm] at hsum
  have : ((κ : ℝ) : ℂ) = 6 / (π : ℂ) ^ 2 := by rw [κ]; push_cast; rfl
  rw [← this] at hsum
  exact Complex.hasSum_ofReal.mp hsum

theorem summable_moebius_div_sq : Summable (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) :=
  hasSum_moebius_div_sq.summable

/-- `κ ∈ [0.6079267, 0.6079274]`. -/
theorem κ_lo : (0.6079267 : ℝ) ≤ κ := by
  rw [κ, le_div_iff₀ (by positivity)]
  have := Real.pi_lt_d6
  nlinarith [Real.pi_pos, mul_pos (sub_pos.2 this) (by linarith [Real.pi_pos] : 0 < 3.141593 + π)]

theorem κ_hi : κ ≤ (0.6079274 : ℝ) := by
  rw [κ, div_le_iff₀ (by positivity)]
  have := Real.pi_gt_d6
  nlinarith [Real.pi_pos, mul_pos (sub_pos.2 this) (by linarith [Real.pi_pos] : 0 < 3.141592 + π)]

theorem κ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) κ_lo

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.Kappa

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Certified rational bounds for `log` and `√`

`logLo q ≤ log q ≤ logHi q` and `sqrtLo q ≤ √q ≤ sqrtHi q` for rational `q > 0`, by functions that
the kernel evaluates (`decide +kernel`): only structural recursion and `Nat`/`Int` arithmetic.

`log` uses `log q = e log 2 + log r` with `r = q/2^e ∈ [1, 2)`, `r` rounded outward to a multiple
of `2⁻⁴⁰`, and the series `log((1+t)/(1−t)) = 2 ∑ t^{2k+1}/(2k+1)` with `t = (r−1)/(r+1) ≤ 1/3`.
The square roots are found by Newton's method with fuel and then checked, so their soundness does
not depend on the convergence of the iteration.
-/

namespace TernaryGoldbach.RSBounds.Moebius003.LogCert

open Real Finset

/-! ### The series -/

/-- `∑_{k < n} t^{2k+1}/(2k+1)`. -/
def atanhSum (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atanhSum t n + t ^ (2 * n + 1) / (2 * n + 1)

theorem atanhSum_cast (t : ℚ) (n : ℕ) :
    (atanhSum t n : ℝ) = ∑ k ∈ range n, (t : ℝ) ^ (2 * k + 1) / (2 * k + 1) := by
  induction n with
  | zero => simp [atanhSum]
  | succ n ih => rw [atanhSum, sum_range_succ, ← ih]; push_cast; ring

theorem hasSum_atanh {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * t ^ (2 * k + 1))
      (Real.log ((1 + t) / (1 - t))) := by
  have := Real.hasSum_log_sub_log_of_abs_lt_one (x := t) (by rw [abs_of_nonneg h0]; exact h1)
  rwa [← Real.log_div (by linarith) (by linarith)] at this

theorem log_ge_atanhSum {t : ℚ} (h0 : 0 ≤ t) (h1 : t < 1) (n : ℕ) :
    2 * (atanhSum t n : ℝ) ≤ Real.log ((1 + t) / (1 - t)) := by
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have h1' : (t : ℝ) < 1 := by exact_mod_cast h1
  have hs := hasSum_atanh h0' h1'
  have := sum_le_hasSum (range n) (fun i _ => by positivity) hs
  rw [atanhSum_cast, mul_sum]
  refine le_trans (le_of_eq ?_) this
  exact sum_congr rfl fun k _ => by ring

theorem log_le_atanhSum {t : ℚ} (h0 : 0 ≤ t) (h1 : t < 1) (n : ℕ) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (atanhSum t n : ℝ) + 2 * (t : ℝ) ^ (2 * n + 1) / ((2 * n + 1) * (1 - (t : ℝ) ^ 2)) := by
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have h1' : (t : ℝ) < 1 := by exact_mod_cast h1
  have hs := hasSum_atanh h0' h1'
  have htail := (hasSum_nat_add_iff' n).2 hs
  have ht2 : (t : ℝ) ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (by positivity) ht2).mul_left
    (2 * (t : ℝ) ^ (2 * n + 1) / (2 * n + 1))
  have hle := hasSum_le (fun k => ?_) htail hg
  · rw [atanhSum_cast, mul_sum]
    have e1 : ∑ i ∈ range n, (2 : ℝ) * (1 / (2 * (i : ℝ) + 1)) * (t : ℝ) ^ (2 * i + 1) =
        ∑ k ∈ range n, 2 * ((t : ℝ) ^ (2 * k + 1) / (2 * k + 1)) :=
      sum_congr rfl fun k _ => by ring
    rw [e1] at hle
    have e2 : 2 * (t : ℝ) ^ (2 * n + 1) / (2 * n + 1) * (1 - (t : ℝ) ^ 2)⁻¹ =
        2 * (t : ℝ) ^ (2 * n + 1) / ((2 * n + 1) * (1 - (t : ℝ) ^ 2)) := by
      field_simp
    rw [e2] at hle
    linarith
  · show (2 : ℝ) * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (t : ℝ) ^ (2 * (k + n) + 1) ≤ _
    have hk : (2 * ((k + n : ℕ) : ℝ) + 1) ≥ 2 * n + 1 := by push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    rw [show 2 * (k + n) + 1 = (2 * n + 1) + 2 * k by ring, pow_add, pow_mul]
    have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
    have : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * n + 1) :=
      one_div_le_one_div_of_le hpos hk
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * ((t : ℝ) ^ (2 * n + 1) * ((t : ℝ) ^ 2) ^ k)
        ≤ 2 * (1 / (2 * n + 1)) * ((t : ℝ) ^ (2 * n + 1) * ((t : ℝ) ^ 2) ^ k) := by gcongr
      _ = 2 * (t : ℝ) ^ (2 * n + 1) / (2 * n + 1) * ((t : ℝ) ^ 2) ^ k := by ring

/-! ### `log` of a rational in `[1, 2]` -/

/-- Number of series terms. -/
def nTerms : ℕ := 14

/-- `t = (r − 1)/(r + 1)`. -/
def tOf (r : ℚ) : ℚ := (r - 1) / (r + 1)

theorem one_add_tOf_div {r : ℚ} (hr : 0 < r) : (1 + (tOf r : ℝ)) / (1 - tOf r) = r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [tOf]; push_cast
  field_simp
  ring

theorem tOf_nonneg {r : ℚ} (hr : 1 ≤ r) : 0 ≤ tOf r := by
  unfold tOf; apply div_nonneg <;> linarith

theorem tOf_lt_one {r : ℚ} (hr : 0 < r) : tOf r < 1 := by
  unfold tOf; rw [div_lt_one (by linarith)]; linarith

/-- Lower bound for `log r`, `r ≥ 1`. -/
def logLoR (r : ℚ) : ℚ := 2 * atanhSum (tOf r) nTerms

/-- Upper bound for `log r`, `r ≥ 1`. -/
def logHiR (r : ℚ) : ℚ :=
  2 * atanhSum (tOf r) nTerms + 2 * (tOf r) ^ (2 * nTerms + 1) / ((2 * nTerms + 1) * (1 - (tOf r) ^ 2))

theorem logLoR_le {r : ℚ} (hr : 1 ≤ r) : (logLoR r : ℝ) ≤ Real.log r := by
  have := log_ge_atanhSum (tOf_nonneg hr) (tOf_lt_one (by linarith)) nTerms
  rw [one_add_tOf_div (by linarith)] at this
  simp only [logLoR]; push_cast; exact this

theorem le_logHiR {r : ℚ} (hr : 1 ≤ r) : Real.log r ≤ logHiR r := by
  have := log_le_atanhSum (tOf_nonneg hr) (tOf_lt_one (by linarith)) nTerms
  rw [one_add_tOf_div (by linarith)] at this
  simp only [logHiR]; push_cast; exact this

/-- `log 2` bounds. -/
def log2Lo : ℚ := logLoR 2
def log2Hi : ℚ := logHiR 2

theorem log2Lo_le : (log2Lo : ℝ) ≤ Real.log 2 := by
  have := logLoR_le (r := 2) (by norm_num); simpa [log2Lo] using this

theorem le_log2Hi : Real.log 2 ≤ log2Hi := by
  have := le_logHiR (r := 2) (by norm_num); simpa [log2Hi] using this

/-! ### `log` of a positive rational -/

/-- `⌊q⌋`, computed as `q.num / q.den`. -/
def qfloor (q : ℚ) : ℤ := q.num / q.den

/-- `⌈q⌉ = −⌊−q⌋`. -/
def qceil (q : ℚ) : ℤ := -qfloor (-q)

theorem qfloor_eq (q : ℚ) : qfloor q = ⌊q⌋ := (Rat.floor_def' (q := q)).symm

theorem qceil_eq (q : ℚ) : qceil q = ⌈q⌉ := by
  rw [qceil, qfloor_eq, Int.floor_neg, neg_neg]

/-- Precision of the rounding of `r`. -/
def prec : ℕ := 2 ^ 40

/-- For `q ≥ 1`: the exponent `e` with `2^e ≤ ⌊q⌋`. -/
def expo (q : ℚ) : ℕ := Nat.log2 (qfloor q).toNat

/-- Lower bound of `log q` for `q ≥ 1`. -/
def logLoGe1 (q : ℚ) : ℚ :=
  let e := expo q
  let r := q / 2 ^ e
  let r' : ℚ := max 1 (qfloor (r * prec) / prec)
  e * log2Lo + logLoR r'

/-- Upper bound of `log q` for `q ≥ 1`. -/
def logHiGe1 (q : ℚ) : ℚ :=
  let e := expo q
  let r := q / 2 ^ e
  let r' : ℚ := max 1 (qceil (r * prec) / prec)
  e * log2Hi + logHiR r'

/-- Lower bound of `log q` for `q > 0`. -/
def logLo (q : ℚ) : ℚ := if 1 ≤ q then logLoGe1 q else -logHiGe1 q⁻¹

/-- Upper bound of `log q` for `q > 0`. -/
def logHi (q : ℚ) : ℚ := if 1 ≤ q then logHiGe1 q else -logLoGe1 q⁻¹

theorem two_pow_expo_le {q : ℚ} (hq : 1 ≤ q) : ((2 : ℚ) ^ expo q) ≤ q := by
  unfold expo
  rw [qfloor_eq]
  have hf : 1 ≤ ⌊q⌋ := by rw [Int.le_floor]; exact_mod_cast hq
  have hn : (⌊q⌋).toNat ≠ 0 := by omega
  have h1 : 2 ^ Nat.log2 (⌊q⌋).toNat ≤ (⌊q⌋).toNat := Nat.log2_self_le hn
  have h2 : (((⌊q⌋).toNat : ℤ) : ℚ) ≤ q := by
    rw [Int.toNat_of_nonneg (by omega)]; exact Int.floor_le q
  calc ((2 : ℚ) ^ Nat.log2 (⌊q⌋).toNat) = ((2 ^ Nat.log2 (⌊q⌋).toNat : ℕ) : ℚ) := by push_cast; rfl
    _ ≤ ((⌊q⌋).toNat : ℚ) := by exact_mod_cast h1
    _ = (((⌊q⌋).toNat : ℤ) : ℚ) := by push_cast; rfl
    _ ≤ q := h2

theorem aux_lo {q r' : ℚ} {e : ℕ} (h1 : 1 ≤ r') (h2 : r' * 2 ^ e ≤ q) :
    (((e : ℚ) * log2Lo + logLoR r' : ℚ) : ℝ) ≤ Real.log q := by
  have hr0 : (0 : ℝ) < r' := by exact_mod_cast (by linarith : (0 : ℚ) < r')
  have hle : Real.log ((r' : ℝ) * 2 ^ e) ≤ Real.log q :=
    Real.log_le_log (by positivity) (by exact_mod_cast h2)
  rw [Real.log_mul hr0.ne' (by positivity), Real.log_pow] at hle
  have := logLoR_le h1
  have h3 := log2Lo_le
  push_cast
  have he : (0 : ℝ) ≤ e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 he]

theorem aux_hi {q r' : ℚ} {e : ℕ} (hq : 0 < q) (h1 : 1 ≤ r') (h2 : q ≤ r' * 2 ^ e) :
    Real.log q ≤ (((e : ℚ) * log2Hi + logHiR r' : ℚ) : ℝ) := by
  have hr0 : (0 : ℝ) < r' := by exact_mod_cast (by linarith : (0 : ℚ) < r')
  have hle : Real.log q ≤ Real.log ((r' : ℝ) * 2 ^ e) :=
    Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast h2)
  rw [Real.log_mul hr0.ne' (by positivity), Real.log_pow] at hle
  have := le_logHiR h1
  have h3 := le_log2Hi
  push_cast
  have he : (0 : ℝ) ≤ e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 he]

theorem log_eq_expo {q : ℚ} (hq : 1 ≤ q) :
    Real.log q = expo q * Real.log 2 + Real.log ((q / 2 ^ expo q : ℚ) : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by linarith : (0 : ℚ) < q)
  push_cast
  rw [Real.log_div hq'.ne' (by positivity), Real.log_pow]; ring

theorem logLoGe1_le {q : ℚ} (hq : 1 ≤ q) : (logLoGe1 q : ℝ) ≤ Real.log q := by
  have hpe := two_pow_expo_le hq
  unfold logLoGe1
  simp only
  apply aux_lo (le_max_left _ _)
  have hp : (0 : ℚ) < 2 ^ expo q := by positivity
  have hr1 : 1 ≤ q / 2 ^ expo q := by rw [le_div_iff₀ hp]; linarith
  have : max 1 ((qfloor (q / 2 ^ expo q * prec) : ℚ) / prec) ≤ q / 2 ^ expo q := by
    apply max_le hr1
    rw [div_le_iff₀ (by norm_num [prec]), qfloor_eq]
    exact Int.floor_le _
  calc max 1 ((qfloor (q / 2 ^ expo q * prec) : ℚ) / prec) * 2 ^ expo q
      ≤ q / 2 ^ expo q * 2 ^ expo q := by gcongr
    _ = q := by field_simp

theorem le_logHiGe1 {q : ℚ} (hq : 1 ≤ q) : Real.log q ≤ logHiGe1 q := by
  unfold logHiGe1
  simp only
  apply aux_hi (by linarith) (le_max_left _ _)
  have hp : (0 : ℚ) < 2 ^ expo q := by positivity
  have : q / 2 ^ expo q ≤ max 1 ((qceil (q / 2 ^ expo q * prec) : ℚ) / prec) := by
    apply le_max_of_le_right
    rw [le_div_iff₀ (by norm_num [prec]), qceil_eq]
    exact Int.le_ceil _
  calc q = q / 2 ^ expo q * 2 ^ expo q := by field_simp
    _ ≤ max 1 ((qceil (q / 2 ^ expo q * prec) : ℚ) / prec) * 2 ^ expo q := by gcongr

theorem logLo_le {q : ℚ} (hq : 0 < q) : (logLo q : ℝ) ≤ Real.log q := by
  unfold logLo
  split_ifs with h
  · exact logLoGe1_le h
  · push Not at h
    have h1 : 1 ≤ q⁻¹ := by rw [le_inv_comm₀ one_pos hq]; simpa using h.le
    have := le_logHiGe1 h1
    push_cast at this ⊢
    rw [Real.log_inv] at this
    linarith

theorem le_logHi {q : ℚ} (hq : 0 < q) : Real.log q ≤ logHi q := by
  unfold logHi
  split_ifs with h
  · exact le_logHiGe1 h
  · push Not at h
    have h1 : 1 ≤ q⁻¹ := by rw [le_inv_comm₀ one_pos hq]; simpa using h.le
    have := logLoGe1_le h1
    push_cast at this ⊢
    rw [Real.log_inv] at this
    linarith

/-! ### Square roots -/

/-- Newton's iteration for `⌊√n⌋`, with fuel. -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, n, g => if g * g ≤ n then g else isqrtAux f n ((g + n / g) / 2)

/-- An approximation of `⌊√n⌋` (exact when the fuel suffices). -/
def isqrt (n : ℕ) : ℕ := isqrtAux 200 n (2 ^ (Nat.log2 n / 2 + 1))

/-- Precision of the square roots. -/
def sprec : ℕ := 2 ^ 40

/-- A lower bound for `√q`. -/
def sqrtLo (q : ℚ) : ℚ :=
  let n := (qfloor (q * sprec ^ 2)).toNat
  let s : ℚ := (isqrt n : ℚ) / sprec
  if s * s ≤ q then s else 0

/-- An upper bound for `√q`, `q ≥ 0`. -/
def sqrtHi (q : ℚ) : ℚ :=
  let n := (qfloor (q * sprec ^ 2)).toNat
  let s : ℚ := ((isqrt n + 1 : ℕ) : ℚ) / sprec
  if q ≤ s * s ∧ 0 ≤ s then s else q + 1

theorem sqrtLo_le (q : ℚ) : (sqrtLo q : ℝ) ≤ Real.sqrt q := by
  unfold sqrtLo
  simp only
  split_ifs with h
  · have hs : (0 : ℚ) ≤ (isqrt (qfloor (q * sprec ^ 2)).toNat : ℚ) / sprec := by positivity
    have hq0 : (0 : ℚ) ≤ q := le_trans (mul_self_nonneg _) h
    rw [Real.le_sqrt (by exact_mod_cast hs) (by exact_mod_cast hq0)]
    · exact_mod_cast (by nlinarith : ((isqrt (qfloor (q * sprec ^ 2)).toNat : ℚ) / sprec) ^ 2 ≤ q)
  · simp

theorem le_sqrtHi {q : ℚ} (hq : 0 ≤ q) : Real.sqrt q ≤ sqrtHi q := by
  unfold sqrtHi
  simp only
  split_ifs with h
  · rw [Real.sqrt_le_left (by exact_mod_cast h.2)]
    exact_mod_cast (by nlinarith [h.1] : q ≤ (((isqrt (qfloor (q * sprec ^ 2)).toNat + 1 : ℕ) : ℚ) / sprec) ^ 2)
  · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    push_cast
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

end TernaryGoldbach.RSBounds.Moebius003.LogCert

-- end RSBounds.Moebius003.LogCert

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Lemma 5 of the note: squarefree numbers

* (a) `|Q(x) − κx| ≤ 2√x + 1`.
* (b) `∑_{j ≤ J} μ²(j)/√j ≤ κ(2√J − 1) + 4 + log J` (a discrete variant of the note's (b)).
* (d) For `1 ≤ J < D`, with `L = log D`, `ℓ = log J`, and any `e_lo ≤ e_hi` with
  `e_lo ≥ 0` such that `κ log i + e_lo ≤ Q₁(i) ≤ κ log i + e_hi` for `1 ≤ i ≤ J`:
  `∑_{j ≤ J} μ²(j)/(j log(D/j)) ≤ κ (log(L/(L−ℓ)) + 2/(L−ℓ)²) + (e_hi − e_lo)/(L−ℓ) + e_lo/L`.

Part (c) (the bounds for `Q₁(i) − κ log i`) is in `SquarefreeData`.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### `μ²(n) = ∑_{d² ∣ n} μ(d)` -/

theorem dvd_of_sq_dvd_sq_mul {d b a : ℕ} (ha : Squarefree a) (h : d ^ 2 ∣ b ^ 2 * a) : d ∣ b := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h; rcases h with h | h
    · simp_all
    · subst h; simp at ha
  have hg : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_left _ hd
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_left d b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right d b
  have hcop : Nat.Coprime d' b' := by
    have := Nat.coprime_div_gcd_div_gcd (m := d) (n := b) hg
    have e1 : d / Nat.gcd d b = d' := Nat.div_eq_of_eq_mul_left hg (hd'.trans (mul_comm _ _))
    have e2 : b / Nat.gcd d b = b' := Nat.div_eq_of_eq_mul_left hg (hb'.trans (mul_comm _ _))
    rwa [e1, e2] at this
  generalize hG : Nat.gcd d b = g at hd' hb' hg
  subst hd' hb'
  have h2 : d' ^ 2 ∣ b' ^ 2 * a := by
    rw [mul_pow, mul_pow, mul_assoc] at h
    exact (Nat.mul_dvd_mul_iff_left (by positivity)).1 h
  have h3 : d' ^ 2 ∣ a := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_left h2
  have h4 : IsUnit d' := ha d' (by rw [← sq]; exact h3)
  rw [Nat.isUnit_iff] at h4
  rw [h4, mul_one]
  exact Dvd.intro b' rfl

theorem sum_sq_dvd_moebius (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ (Icc 1 n).filter (fun d => d ^ 2 ∣ n), (μ d : ℝ) = (μ n : ℝ) ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
  have hset : (Icc 1 n).filter (fun d => d ^ 2 ∣ n) = b.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd⟩
      exact ⟨dvd_of_sq_dvd_sq_mul hsq (hab ▸ hd), by omega⟩
    · rintro ⟨hd, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hb
      have h1 : d ^ 2 ∣ n := hab ▸ Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hd 2) a
      refine ⟨⟨hdpos, ?_⟩, h1⟩
      calc d ≤ d ^ 2 := by nlinarith
        _ ≤ n := Nat.le_of_dvd (by omega) h1
  rw [hset]
  have hsum : ∑ d ∈ b.divisors, (μ d : ℝ) = if b = 1 then 1 else 0 := by
    have := coe_mul_zeta_apply (f := (μ : ArithmeticFunction ℝ)) (x := b)
    rw [coe_moebius_mul_coe_zeta] at this
    simp only [intCoe_apply] at this
    rw [← this]
    split_ifs with h
    · simp [h]
    · simp [one_apply_ne h]
  rw [hsum]
  by_cases hb1 : b = 1
  · subst hb1
    simp at hab; subst hab
    simp only [↓reduceIte]
    have := moebius_sq_eq_one_of_squarefree hsq
    exact_mod_cast this.symm
  · rw [if_neg hb1]
    have hns : ¬ Squarefree n := by
      intro h
      have := h b (by rw [← hab, ← sq]; exact Dvd.intro a rfl)
      exact hb1 (Nat.isUnit_iff.1 this)
    rw [moebius_eq_zero_of_not_squarefree hns]; simp

/-- `Q(x) = ∑_{d ≤ x} μ(d) ⌊x/d²⌋`. -/
theorem Q_eq_sum (x : ℕ) : Q x = ∑ d ∈ Icc 1 x, (μ d : ℝ) * ((x / d ^ 2 : ℕ) : ℝ) := by
  have h1 : Q x = ∑ n ∈ Icc 1 x, ∑ d ∈ (Icc 1 n).filter (fun d => d ^ 2 ∣ n), (μ d : ℝ) := by
    rw [Q]; exact sum_congr rfl fun n hn => (sum_sq_dvd_moebius n (mem_Icc.1 hn).1).symm
  rw [h1]
  rw [sum_comm' (t' := Icc 1 x) (s' := fun d => (Icc 1 x).filter (fun n => d ^ 2 ∣ n))]
  · refine sum_congr rfl fun d hd => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have : (Icc 1 x).filter (fun n => d ^ 2 ∣ n) = (Ioc 0 x).filter (fun n => d ^ 2 ∣ n) := by
      rw [Icc_one_eq_Ioc_zero]
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
  · intro n d
    simp only [mem_Icc, mem_filter]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, ⟨hd1, hd2⟩, hdn⟩
      exact ⟨⟨⟨hn1, hn2⟩, hdn⟩, hd1, le_trans hd2 hn2⟩
    · rintro ⟨⟨⟨hn1, hn2⟩, hdn⟩, hd1, hd2⟩
      refine ⟨⟨hn1, hn2⟩, ⟨hd1, ?_⟩, hdn⟩
      calc d ≤ d ^ 2 := by nlinarith
        _ ≤ n := Nat.le_of_dvd (by omega) hdn

/-! ### Lemma 5(a) -/

theorem sum_inv_sq_le (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    ∑ k ∈ range K, 1 / ((m + k : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 + 1 / m - 1 / ((m + K - 1 : ℕ) : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [sum_range_succ]
    have h1 : (1 : ℝ) ≤ ((m + K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + K - 1)
    have e1 : ((m + K : ℕ) : ℝ) = ((m + K - 1 : ℕ) : ℝ) + 1 := by
      rw [show m + K = (m + K - 1) + 1 by omega]; push_cast; ring
    have e2 : ((m + (K + 1) - 1 : ℕ) : ℝ) = ((m + K - 1 : ℕ) : ℝ) + 1 := by
      rw [show m + (K + 1) - 1 = (m + K - 1) + 1 by omega]; push_cast; ring
    rw [e1, e2]
    set t := ((m + K - 1 : ℕ) : ℝ)
    have : 1 / (t + 1) ^ 2 ≤ 1 / t - 1 / (t + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem tsum_tail_le (m : ℕ) (hm : 1 ≤ m) :
    |∑' k : ℕ, (μ (k + m) : ℝ) / ((k + m : ℕ) : ℝ) ^ 2| ≤ 1 / (m : ℝ) ^ 2 + 1 / m := by
  have hs : Summable (fun k : ℕ => (μ (k + m) : ℝ) / ((k + m : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff m).2 summable_moebius_div_sq
  have hsa : Summable (fun k : ℕ => 1 / ((k + m : ℕ) : ℝ) ^ 2) := by
    have := (summable_nat_add_iff m).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  calc |∑' k : ℕ, (μ (k + m) : ℝ) / ((k + m : ℕ) : ℝ) ^ 2|
      ≤ ∑' k : ℕ, 1 / ((k + m : ℕ) : ℝ) ^ 2 := by
        have h1 := norm_tsum_le_tsum_norm (f := fun k : ℕ => (μ (k + m) : ℝ) / ((k + m : ℕ) : ℝ) ^ 2)
          hs.norm
        simp only [Real.norm_eq_abs] at h1
        refine h1.trans (Summable.tsum_le_tsum (fun k => ?_) hs.abs hsa)
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + m : ℕ) : ℝ) ^ 2)]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one' _) (by positivity)
    _ ≤ 1 / (m : ℝ) ^ 2 + 1 / m := by
        refine hsa.tsum_le_of_sum_range_le fun K => ?_
        rcases Nat.eq_zero_or_pos K with rfl | hK
        · simp; positivity
        · have := sum_inv_sq_le m K hm hK
          have h0 : (0 : ℝ) ≤ 1 / ((m + K - 1 : ℕ) : ℝ) := by positivity
          calc ∑ i ∈ range K, 1 / ((i + m : ℕ) : ℝ) ^ 2
              = ∑ k ∈ range K, 1 / ((m + k : ℕ) : ℝ) ^ 2 :=
                sum_congr rfl fun k _ => by rw [add_comm]
            _ ≤ _ := this
            _ ≤ _ := by linarith

theorem nat_div_cast_bounds (x n : ℕ) (hn : 0 < n) :
    (x : ℝ) / n - 1 < ((x / n : ℕ) : ℝ) ∧ ((x / n : ℕ) : ℝ) ≤ (x : ℝ) / n := by
  have h1 := Nat.floor_div_eq_div (K := ℝ) x n
  constructor
  · rw [← h1]; have := Nat.lt_floor_add_one ((x : ℝ) / n); linarith
  · exact Nat.cast_div_le

/-- **Lemma 5(a)**: `|Q(x) − κx| ≤ 2√x + 1`. -/
theorem abs_Q_sub_le (x : ℕ) : |Q x - κ * x| ≤ 2 * Real.sqrt x + 1 := by
  set z := Nat.sqrt x with hz
  have hzx : z ≤ x := Nat.sqrt_le_self x
  have hQ : Q x = ∑ d ∈ Icc 1 z, (μ d : ℝ) * ((x / d ^ 2 : ℕ) : ℝ) := by
    rw [Q_eq_sum]
    have hsub : Icc 1 z ⊆ Icc 1 x := Icc_subset_Icc le_rfl hzx
    rw [← sum_subset hsub]
    intro d hd hdn
    simp only [mem_Icc, not_and, not_le] at hd hdn
    have hlt : z < d := hdn hd.1
    have : x < d ^ 2 := by
      exact Nat.sqrt_lt'.1 hlt
    rw [Nat.div_eq_of_lt this]; simp
  have hκ : κ = ∑ d ∈ Icc 1 z, (μ d : ℝ) / (d : ℝ) ^ 2 +
      ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2 := by
    rw [← hasSum_moebius_div_sq.tsum_eq, ← summable_moebius_div_sq.sum_add_tsum_nat_add (z + 1)]
    congr 1
    have hr : range (z + 1) = insert 0 (Icc 1 z) := by
      ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hr, sum_insert (by simp)]; simp
  have hsx : (z : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' x
  have hxz : (x : ℝ) < ((z : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' x
  have hsxz : Real.sqrt x < (z : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; exact hxz
  -- the main decomposition
  have hdec : Q x - κ * x = ∑ d ∈ Icc 1 z, (μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2) -
      x * ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2 := by
    rw [hQ, hκ, add_mul, mul_comm (∑' k : ℕ, _) (x : ℝ)]
    simp only [mul_sub, sum_sub_distrib, sum_mul]
    have : ∀ d ∈ Icc 1 z, (μ d : ℝ) / (d : ℝ) ^ 2 * x = (μ d : ℝ) * ((x : ℝ) / (d : ℝ) ^ 2) :=
      fun d _ => by ring
    rw [sum_congr rfl this]; ring
  have h1 : |∑ d ∈ Icc 1 z, (μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| ≤ z := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d ∈ Icc 1 z, |(μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| ≤ 1 := by
      intro d hd
      have hd0 : 0 < d ^ 2 := by have := (mem_Icc.1 hd).1; positivity
      obtain ⟨h1, h2⟩ := nat_div_cast_bounds x (d ^ 2) hd0
      push_cast at h1 h2
      rw [abs_mul]
      have : |((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc |(μ d : ℝ)| * |((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2| ≤ 1 * 1 :=
            mul_le_mul (abs_moebius_le_one' d) this (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp
  have h2 : |(x : ℝ) * ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2| ≤
      1 + Real.sqrt x := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x)]
    have ht := tsum_tail_le (z + 1) (by omega)
    have hz1 : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    push_cast at ht
    calc (x : ℝ) * |∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2|
        ≤ x * (1 / ((z : ℝ) + 1) ^ 2 + 1 / ((z : ℝ) + 1)) := by
          gcongr; push_cast; exact ht
      _ = x / ((z : ℝ) + 1) ^ 2 + x / ((z : ℝ) + 1) := by ring
      _ ≤ 1 + Real.sqrt x := by
          gcongr
          · rw [div_le_one (by positivity)]; exact hxz.le
          · rw [div_le_iff₀ hz1]
            have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) x)
            nlinarith [Real.sqrt_nonneg (x : ℝ)]
  rw [hdec]
  calc |∑ d ∈ Icc 1 z, (μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2) -
        x * ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2|
      ≤ |∑ d ∈ Icc 1 z, (μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| +
        |(x : ℝ) * ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2| := abs_sub _ _
    _ ≤ z + (1 + Real.sqrt x) := add_le_add h1 h2
    _ ≤ 2 * Real.sqrt x + 1 := by linarith

theorem Q_le (x : ℕ) : Q x ≤ κ * x + 2 * Real.sqrt x + 1 := by
  have := abs_Q_sub_le x; rw [abs_le] at this; linarith

theorem Q_ge (x : ℕ) : κ * x - 2 * Real.sqrt x - 1 ≤ Q x := by
  have := abs_Q_sub_le x; rw [abs_le] at this; linarith

/-! ### Lemma 5(b) -/

theorem inv_sqrt_le_two_mul_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt (k + 1 : ℕ) ≤ 2 * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) := by
  have h1 : 0 < Real.sqrt (k + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt k ≤ Real.sqrt (k + 1 : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have h3 : Real.sqrt (k + 1 : ℕ) ^ 2 - Real.sqrt k ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [div_le_iff₀ h1]
  nlinarith [Real.sqrt_nonneg (k : ℝ)]

theorem sum_inv_sqrt_le (J : ℕ) (hJ : 1 ≤ J) :
    ∑ k ∈ Icc 1 J, 1 / Real.sqrt k ≤ 2 * Real.sqrt J - 1 := by
  induction J, hJ using Nat.le_induction with
  | base => simp; norm_num
  | succ J hJ ih =>
    rw [sum_Icc_succ_top (by omega)]
    have := inv_sqrt_le_two_mul_sub hJ
    linarith

theorem one_sub_sqrt_div_le (i : ℕ) (hi : 1 ≤ i) :
    1 - Real.sqrt i / Real.sqrt (i + 1 : ℕ) ≤ 1 / (2 * i + 1) := by
  set a := Real.sqrt i
  set b := Real.sqrt (i + 1 : ℕ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have ha2 : a ^ 2 = i := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = i + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have e1 : (2 * (i : ℝ) + 1) = a ^ 2 + b ^ 2 := by rw [ha2, hb2]; ring
  have e2 : b ^ 2 - a ^ 2 = 1 := by rw [ha2, hb2]; ring
  rw [one_sub_div hb.ne', div_le_div_iff₀ hb (by positivity), e1, one_mul]
  nlinarith [mul_nonneg ha (sq_nonneg (b - a))]

theorem two_div_le_log (i : ℕ) (hi : 1 ≤ i) : 2 / (2 * (i : ℝ) + 1) ≤ Real.log (1 + 1 / (i : ℝ)) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  set t : ℝ := 1 / (2 * i + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hs := LogCert.hasSum_atanh ht0 ht1
  have := sum_le_hasSum (range 1) (fun k _ => by positivity) hs
  simp at this
  have e : (1 + t) / (1 - t) = 1 + 1 / (i : ℝ) := by
    simp only [t]; field_simp; ring
  rw [e] at this
  calc 2 / (2 * (i : ℝ) + 1) = 2 * t := by simp only [t]; ring
    _ ≤ _ := by linarith

theorem sum_log_one_add_inv (J : ℕ) :
    ∑ i ∈ Ico 1 J, Real.log (1 + 1 / (i : ℝ)) = Real.log J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have : ∀ i ∈ Ico 1 J, Real.log (1 + 1 / (i : ℝ)) =
      Real.log (((i + 1 : ℕ) : ℝ)) - Real.log ((i : ℕ) : ℝ) := by
    intro i hi; rw [← log_succ_sub_log (mem_Ico.1 hi).1]; push_cast; ring
  rw [sum_congr rfl this, sum_Ico_sub_telescope (fun i => Real.log ((i : ℕ) : ℝ)) hJ]
  simp

/-- **Lemma 5(b)** (discrete form). -/
theorem sum_sq_div_sqrt_le (J : ℕ) :
    ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / Real.sqrt j ≤ κ * (2 * Real.sqrt J - 1) + 4 + Real.log J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp; linarith [κ_hi]
  set g : ℕ → ℝ := fun j => 1 / Real.sqrt j with hg
  have habel := sum_mul_eq_abel (fun j => (μ j : ℝ) ^ 2) g J
  have hl : ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / Real.sqrt j = ∑ k ∈ Icc 1 J, (μ k : ℝ) ^ 2 * g k :=
    sum_congr rfl fun k _ => by simp only [hg]; ring
  rw [hl, habel]
  change Q J * g J - ∑ i ∈ Ico 1 J, Q i * (g (i + 1) - g i) ≤ _
  have hgdec : ∀ i : ℕ, 1 ≤ i → 0 ≤ g i - g (i + 1) := by
    intro i hi
    simp only [hg, sub_nonneg]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast hi))
    exact Real.sqrt_le_sqrt (by push_cast; linarith)
  have hgJ : 0 ≤ g J := by simp only [hg]; positivity
  set B : ℕ → ℝ := fun i => κ * i + 2 * Real.sqrt i + 1 with hB
  have step1 : Q J * g J - ∑ i ∈ Ico 1 J, Q i * (g (i + 1) - g i) ≤
      B J * g J + ∑ i ∈ Ico 1 J, B i * (g i - g (i + 1)) := by
    have e : Q J * g J - ∑ i ∈ Ico 1 J, Q i * (g (i + 1) - g i) =
        Q J * g J + ∑ i ∈ Ico 1 J, Q i * (g i - g (i + 1)) := by
      rw [sub_eq_add_neg, ← sum_neg_distrib]; congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    gcongr with i hi
    · exact Q_le J
    · exact hgdec i (mem_Ico.1 hi).1
    · exact Q_le i
  -- the `κ` part: `J g(J) + ∑ i (g i − g(i+1)) = ∑_{k ≤ J} g(k)`
  have hκpart := sum_mul_eq_abel (fun _ => (1 : ℝ)) g J
  simp only [one_mul, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    at hκpart
  have hsqrt := sum_inv_sqrt_le J hJ
  have hsg : ∑ k ∈ Icc 1 J, g k = ∑ k ∈ Icc 1 J, 1 / Real.sqrt k := rfl
  -- the error part
  have herr1 : (2 * Real.sqrt J + 1) * g J ≤ 3 := by
    simp only [hg]
    have h1 : (1 : ℝ) ≤ Real.sqrt J := by rw [Real.one_le_sqrt]; exact_mod_cast hJ
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have herr2 : ∑ i ∈ Ico 1 J, (2 * Real.sqrt i) * (g i - g (i + 1)) ≤ Real.log J := by
    rw [← sum_log_one_add_inv J]
    refine sum_le_sum fun i hi => ?_
    have hi1 := (mem_Ico.1 hi).1
    have hs : 0 < Real.sqrt i := Real.sqrt_pos.2 (by exact_mod_cast hi1)
    have e : (2 * Real.sqrt i) * (g i - g (i + 1)) = 2 * (1 - Real.sqrt i / Real.sqrt (i + 1 : ℕ)) := by
      simp only [hg]; field_simp
    rw [e]
    have := one_sub_sqrt_div_le i hi1
    have := two_div_le_log i hi1
    have : 2 * (1 - Real.sqrt i / Real.sqrt (i + 1 : ℕ)) ≤ 2 / (2 * (i : ℝ) + 1) := by
      rw [show 2 / (2 * (i : ℝ) + 1) = 2 * (1 / (2 * i + 1)) by ring]; linarith
    linarith
  have herr3 : ∑ i ∈ Ico 1 J, (g i - g (i + 1)) ≤ 1 := by
    have := sum_Ico_sub_telescope g hJ
    rw [show ∑ i ∈ Ico 1 J, (g i - g (i + 1)) = -∑ i ∈ Ico 1 J, (g (i + 1) - g i) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring, this]
    simp only [hg, Nat.cast_one, Real.sqrt_one, div_one]
    have : 0 ≤ 1 / Real.sqrt J := by positivity
    linarith
  have e1 : ∑ i ∈ Ico 1 J, B i * (g i - g (i + 1)) =
      κ * ∑ i ∈ Ico 1 J, (i : ℝ) * (g i - g (i + 1)) +
      ∑ i ∈ Ico 1 J, (2 * Real.sqrt i) * (g i - g (i + 1)) + ∑ i ∈ Ico 1 J, (g i - g (i + 1)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [hB]; ring
  have e2 : ∑ i ∈ Ico 1 J, (i : ℝ) * (g i - g (i + 1)) = -∑ i ∈ Ico 1 J, (i : ℝ) * (g (i + 1) - g i) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hBJ : B J * g J = κ * (J * g J) + (2 * Real.sqrt J + 1) * g J := by simp only [hB]; ring
  have hκ := κ_pos
  have hsum_g : (J : ℝ) * g J - ∑ i ∈ Ico 1 J, (i : ℝ) * (g (i + 1) - g i) ≤ 2 * Real.sqrt J - 1 := by
    rw [← hκpart]; exact hsqrt
  have := mul_le_mul_of_nonneg_left hsum_g hκ.le
  calc Q J * g J - ∑ i ∈ Ico 1 J, Q i * (g (i + 1) - g i)
      ≤ B J * g J + ∑ i ∈ Ico 1 J, B i * (g i - g (i + 1)) := step1
    _ ≤ κ * (2 * Real.sqrt J - 1) + 4 + Real.log J := by
        rw [e1, e2, hBJ]; nlinarith

/-! ### Lemma 5(d) -/

theorem sum_delta_sq_le (J : ℕ) :
    ∑ k ∈ Icc 1 J, (Real.log k - Real.log ((k : ℝ) - 1)) ^ 2 ≤ 2 := by
  have key : ∀ J : ℕ, 2 ≤ J →
      ∑ k ∈ Icc 1 J, (Real.log k - Real.log ((k : ℝ) - 1)) ^ 2 ≤ 2 - 1 / ((J : ℝ) - 1) := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base =>
      rw [show Icc 1 2 = {1, 2} by rfl, sum_pair (by norm_num)]
      have h1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      norm_num
      rw [abs_le]; constructor <;> linarith
    | succ J hJ ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
      push_cast
      rw [add_sub_cancel_right]
      have hd : Real.log ((J : ℝ) + 1) - Real.log J ≤ 1 / J := by
        have := log_succ_sub_log (n := J) (by omega)
        rw [this]
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (J : ℝ) by positivity)
        linarith
      have hd0 : 0 ≤ Real.log ((J : ℝ) + 1) - Real.log J :=
        sub_nonneg.2 (Real.log_le_log (by positivity) (by linarith))
      have : (Real.log ((J : ℝ) + 1) - Real.log J) ^ 2 ≤ 1 / (J : ℝ) ^ 2 := by
        rw [one_div, ← inv_pow, ← one_div]; exact pow_le_pow_left₀ hd0 hd 2
      have h3 : 1 / (J : ℝ) ^ 2 ≤ 1 / ((J : ℝ) - 1) - 1 / J := by
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      linarith
  rcases Nat.lt_or_ge J 2 with h | h
  · interval_cases J
    · simp
    · simp
  · have := key J h
    have : 0 < 1 / ((J : ℝ) - 1) := by
      have : (2 : ℝ) ≤ J := by exact_mod_cast h
      apply div_pos one_pos; linarith
    linarith

/-- **Lemma 5(d)** (discrete form). -/
theorem sum_sq_div_log_le {J : ℕ} {D eLo eHi : ℝ} (hJ : 1 ≤ J) (hJD : (J : ℝ) < D)
    (hQ1 : ∀ i : ℕ, 1 ≤ i → i ≤ J → κ * Real.log i + eLo ≤ Q1 i ∧ Q1 i ≤ κ * Real.log i + eHi) :
    ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) ≤
      κ * (Real.log (Real.log D / (Real.log D - Real.log J)) + 2 / (Real.log D - Real.log J) ^ 2) +
        (eHi - eLo) / (Real.log D - Real.log J) + eLo / Real.log D := by
  set L := Real.log D with hL
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hD : 0 < D := by linarith
  have hLℓ : Real.log J < L := Real.log_lt_log (by linarith) hJD
  have hℓ0 : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg hJ1
  have hL0 : 0 < L := by linarith
  set g : ℕ → ℝ := fun j => 1 / (L - Real.log j) with hg
  have hlogle : ∀ j : ℕ, j ≤ J → Real.log j ≤ Real.log J := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [hℓ0]
    · exact Real.log_le_log (by exact_mod_cast hj0) (by exact_mod_cast hj)
  have hgpos : ∀ j : ℕ, j ≤ J → 0 < g j := by
    intro j hj; simp only [hg]; have := hlogle j hj; apply div_pos one_pos; linarith
  have hginc : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ J → 0 ≤ g (i + 1) - g i := by
    intro i hi hiJ
    simp only [hg, sub_nonneg]
    have h1 := hlogle (i + 1) hiJ
    have h2 : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hi) (by push_cast; linarith)
    apply one_div_le_one_div_of_le (by linarith); linarith
  have hl : ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) =
      ∑ k ∈ Icc 1 J, (μ k : ℝ) ^ 2 / k * g k := by
    refine sum_congr rfl fun k hk => ?_
    have hk1 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
    simp only [hg]
    rw [Real.log_div hD.ne' hk1.ne', ← hL]
    have : 0 < L - Real.log k := by have := hlogle k (mem_Icc.1 hk).2; linarith
    field_simp
  rw [hl, sum_mul_eq_abel]
  change Q1 J * g J - ∑ i ∈ Ico 1 J, Q1 i * (g (i + 1) - g i) ≤ _
  have step1 : Q1 J * g J - ∑ i ∈ Ico 1 J, Q1 i * (g (i + 1) - g i) ≤
      (κ * Real.log J + eHi) * g J - ∑ i ∈ Ico 1 J, (κ * Real.log i + eLo) * (g (i + 1) - g i) := by
    have h1 : Q1 J * g J ≤ (κ * Real.log J + eHi) * g J :=
      mul_le_mul_of_nonneg_right (hQ1 J hJ le_rfl).2 (hgpos J le_rfl).le
    have h2 : ∑ i ∈ Ico 1 J, (κ * Real.log i + eLo) * (g (i + 1) - g i) ≤
        ∑ i ∈ Ico 1 J, Q1 i * (g (i + 1) - g i) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_right (hQ1 i hi1 hi2.le).1 (hginc i hi1 hi2)
    linarith
  -- the `κ` bracket
  set f : ℕ → ℝ := fun k => Real.log k - Real.log ((k : ℝ) - 1) with hf
  have hfsum : ∀ i : ℕ, ∑ k ∈ Icc 1 i, f k = Real.log i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [sum_Icc_succ_top (by omega), ih]; simp only [hf]; push_cast; rw [add_sub_cancel_right]; ring
  have hbr := sum_mul_eq_abel f g J
  simp only [hfsum] at hbr
  have hκbr : ∑ k ∈ Icc 1 J, f k * g k ≤
      Real.log (L / (L - Real.log J)) + 2 / (L - Real.log J) ^ 2 := by
    have hpt : ∀ k ∈ Icc 1 J, f k * g k ≤
        (Real.log (L - Real.log ((k : ℝ) - 1)) - Real.log (L - Real.log k)) +
          f k ^ 2 / (L - Real.log J) ^ 2 := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      set a := Real.log ((k : ℝ) - 1)
      set b := Real.log (k : ℝ)
      have ha0 : 0 ≤ a ∨ (k : ℝ) - 1 = 0 := by
        rcases eq_or_lt_of_le hk1' with h | h
        · right; linarith
        · left; exact Real.log_nonneg (by
            have : (2 : ℝ) ≤ k := by
              have : 2 ≤ k := by
                by_contra hc; push Not at hc
                have : k = 1 := by omega
                subst this; simp at h
              exact_mod_cast this
            linarith)
      have ha : 0 ≤ a := by rcases ha0 with h | h <;> simp_all [a]
      have hab : a ≤ b := by
        rcases eq_or_lt_of_le hk1' with h | h
        · simp only [a, b, ← h]; simp
        · exact Real.log_le_log (by linarith) (by linarith)
      have hbJ : b ≤ Real.log J := hlogle k hk2
      have hLb : 0 < L - b := by linarith
      have hLa : L - b ≤ L - a := by linarith
      simp only [hf, hg]
      change (b - a) * (1 / (L - b)) ≤ (Real.log (L - a) - Real.log (L - b)) + (b - a) ^ 2 / (L - Real.log J) ^ 2
      have hLa0 : 0 < L - a := by linarith
      have e1 : (b - a) * (1 / (L - b)) = (b - a) / (L - a) + (b - a) ^ 2 / ((L - a) * (L - b)) := by
        field_simp; ring
      rw [e1]
      have i1 : (b - a) / (L - a) ≤ Real.log (L - a) - Real.log (L - b) := by
        rw [← Real.log_div hLa0.ne' hLb.ne']
        have := Real.one_sub_inv_le_log_of_pos (show 0 < (L - a) / (L - b) by positivity)
        rw [inv_div] at this
        have e2 : 1 - (L - b) / (L - a) = (b - a) / (L - a) := by field_simp; ring
        linarith
      have i2 : (b - a) ^ 2 / ((L - a) * (L - b)) ≤ (b - a) ^ 2 / (L - Real.log J) ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by nlinarith)
        rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← sum_div]
    have htel : ∑ k ∈ Icc 1 J, (Real.log (L - Real.log ((k : ℝ) - 1)) - Real.log (L - Real.log k)) =
        Real.log L - Real.log (L - Real.log J) := by
      have := sum_Icc_sub_telescope (fun k : ℕ => -Real.log (L - Real.log ((k : ℝ) - 1))) J
      rw [show ∑ k ∈ Icc 1 J, (Real.log (L - Real.log ((k : ℝ) - 1)) - Real.log (L - Real.log k)) =
        ∑ k ∈ Icc 1 J, (-Real.log (L - Real.log (((k + 1 : ℕ) : ℝ) - 1)) -
          -Real.log (L - Real.log ((k : ℝ) - 1))) from sum_congr rfl fun k _ => by
            push_cast; rw [add_sub_cancel_right]; ring,
        this]
      push_cast; rw [add_sub_cancel_right]; simp; ring
    rw [htel, ← Real.log_div hL0.ne' (by linarith : L - Real.log J ≠ 0)]
    gcongr
    · exact sum_delta_sq_le J
  have hg1 : g 1 = 1 / L := by simp [hg]
  have hgJ : g J = 1 / (L - Real.log J) := rfl
  have htel' : ∑ i ∈ Ico 1 J, (g (i + 1) - g i) = g J - g 1 := sum_Ico_sub_telescope g hJ
  have hfinal : (κ * Real.log J + eHi) * g J - ∑ i ∈ Ico 1 J, (κ * Real.log i + eLo) * (g (i + 1) - g i) =
      κ * ∑ k ∈ Icc 1 J, f k * g k + (eHi - eLo) * g J + eLo * g 1 := by
    have e : ∑ i ∈ Ico 1 J, (κ * Real.log i + eLo) * (g (i + 1) - g i) =
        κ * ∑ i ∈ Ico 1 J, Real.log i * (g (i + 1) - g i) + eLo * ∑ i ∈ Ico 1 J, (g (i + 1) - g i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e, hbr, htel']; ring
  have hκ := κ_pos
  calc Q1 J * g J - ∑ i ∈ Ico 1 J, Q1 i * (g (i + 1) - g i)
      ≤ _ := step1
    _ = _ := hfinal
    _ ≤ κ * (Real.log (L / (L - Real.log J)) + 2 / (L - Real.log J) ^ 2) + (eHi - eLo) * g J + eLo * g 1 := by
        gcongr
    _ = _ := by rw [hg1, hgJ]; ring

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.Squarefree

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Lemma 7 of the note: consequences of (M), and two sums

* (M) in the form `|M(n)| ≤ 0.571 √n`, `33 ≤ n ≤ 10⁹`.
* (a) `S(33) ≤ 5.33`, `S(x) ≤ S(33) + 2c_M(√(x−1) − √32)` for `33 ≤ x ≤ X₀ + 1`; `S(X₀) ≤ I₀ = 36113`.
* (b) `|C₀| ≤ 1743`.
* (d) `∑_{X₀ ≤ t < u} 1/log² t ≤ λ₀ u/log² u` with `λ₀ = 1.107`.
* (e) `∑_{a ≤ t < b} 1/log t ≤ b/(log b − 2) − a/(log a − 2)` for `log a ≥ 5`.

Lemma 7(c) is `Range2`.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius

/-- `c_M = 0.571`. -/
noncomputable def cM : ℝ := 0.571

/-- (M) as `|M(n)| ≤ 0.571 √n`. -/
theorem abs_M_le_sqrt (h : Inputs) {n : ℕ} (h1 : 33 ≤ n) (h2 : n ≤ X0) :
    |M n| ≤ cM * Real.sqrt n := by
  have hM := h.Mert n h1 (by simpa [X0] using h2)
  have hcast : M n = ((∑ k ∈ Icc 1 n, μ k : ℤ) : ℝ) := by rw [M]; push_cast; rfl
  have hR : (10 : ℝ) ^ 6 * M n ^ 2 ≤ 326041 * n := by
    rw [hcast]; exact_mod_cast hM
  have hsq : M n ^ 2 ≤ (cM * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; simp only [cM]; nlinarith
  exact abs_le_of_sq_le_sq' hsq (by unfold cM; positivity) |> fun h => abs_le.2 h

theorem log_one_add_inv_le (t : ℕ) (ht : 1 ≤ t) : Real.log (1 + 1 / (t : ℝ)) ≤ 1 / t := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (t : ℝ) by positivity)
  linarith

/-- `S(33) ≤ 5.33`. -/
theorem S33_le : S 33 ≤ 5.33 := by
  have h1 : S 33 ≤ ∑ t ∈ Ico 1 33, |M t| * (1 / (t : ℝ)) := by
    refine sum_le_sum fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (log_one_add_inv_le t (mem_Ico.1 ht).1) (abs_nonneg _)
  refine h1.trans (le_of_eq_of_le ?_ (show (384190016043739 / 72201776446800 : ℝ) ≤ 5.33 by norm_num))
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.cast_ofNat, M_val_1, M_val_2, M_val_3, M_val_4, M_val_5, M_val_6, M_val_7, M_val_8, M_val_9, M_val_10, M_val_11, M_val_12, M_val_13, M_val_14, M_val_15, M_val_16, M_val_17, M_val_18, M_val_19, M_val_20, M_val_21, M_val_22, M_val_23, M_val_24, M_val_25, M_val_26, M_val_27, M_val_28, M_val_29, M_val_30, M_val_31, M_val_32]
  norm_num

/-- Lemma 7(a). -/
theorem S_le (h : Inputs) {x : ℕ} (h1 : 33 ≤ x) (h2 : x ≤ X0 + 1) :
    S x ≤ S 33 + 2 * cM * (Real.sqrt (x - 1 : ℕ) - Real.sqrt 32) := by
  induction x, h1 using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [S_succ (by omega)]
    have ih' := ih (by omega)
    have hM := abs_M_le_sqrt h hx (by omega)
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
    have hl := log_one_add_inv_le x (by omega)
    have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
    have hlog0 : 0 ≤ Real.log (1 + 1 / (x : ℝ)) := by
      have : 0 ≤ 1 / (x : ℝ) := by positivity
      exact Real.log_nonneg (by linarith)
    have hterm : |M x| * Real.log (1 + 1 / (x : ℝ)) ≤ cM * (1 / Real.sqrt x) := by
      have hsq : Real.sqrt (x : ℝ) * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      have e : (cM * Real.sqrt x) * (1 / (x : ℝ)) = cM * (1 / Real.sqrt x) := by
        have h1 : Real.sqrt (x : ℝ) / x = 1 / Real.sqrt x := by
          rw [div_eq_div_iff hxpos.ne' hsx.ne', one_mul, hsq]
        rw [mul_assoc, mul_one_div, h1]
      calc |M x| * Real.log (1 + 1 / (x : ℝ)) ≤ (cM * Real.sqrt x) * (1 / x) :=
            mul_le_mul hM hl hlog0 (by positivity)
        _ = cM * (1 / Real.sqrt x) := e
    have h3 : 1 / Real.sqrt x ≤ 2 * (Real.sqrt x - Real.sqrt (x - 1 : ℕ)) := by
      have := inv_sqrt_le_two_mul_sub (k := x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at this
      exact this
    rw [show x + 1 - 1 = x by omega]
    nlinarith

/-- `I₀ = 36113`. -/
noncomputable def I0B : ℝ := 36113

/-- `C₀ ≤ 1743`. -/
noncomputable def C0B : ℝ := 1743

theorem S_X0_le (h : Inputs) : S X0 ≤ I0B := by
  have h1 := S_le h (x := X0) (by norm_num [X0]) (by omega)
  have h2 := S33_le
  have h3 : Real.sqrt ((X0 - 1 : ℕ) : ℝ) ≤ 31623 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num [X0]
  have h4 : (5.656 : ℝ) ≤ Real.sqrt 32 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  unfold I0B; unfold cM at h1; linarith

theorem log_X0_ge : (20.72 : ℝ) ≤ Real.log X0 := by
  have h2 : (20.72 : ℚ) ≤ LogCert.logLo (10 ^ 9) := by decide +kernel
  calc (20.72 : ℝ) = ((20.72 : ℚ) : ℝ) := by norm_num
    _ ≤ ((LogCert.logLo (10 ^ 9) : ℚ) : ℝ) := Rat.cast_le.mpr h2
    _ ≤ Real.log (((10 ^ 9 : ℚ)) : ℝ) := LogCert.logLo_le (by norm_num)
    _ = Real.log X0 := by norm_num [X0]

theorem abs_C0_le_C0B (h : Inputs) : |C0| ≤ C0B := by
  have h1 := abs_C0_le
  have h2 := S_X0_le h
  have h3 := log_X0_ge
  have hS : 0 ≤ S X0 := sum_nonneg fun t _ => mul_nonneg (abs_nonneg _)
    (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
                         linarith))
  calc |C0| ≤ S X0 / Real.log X0 := h1
    _ ≤ I0B / 20.72 := div_le_div₀ (by unfold I0B; norm_num) h2 (by norm_num) h3
    _ ≤ C0B := by unfold I0B C0B; norm_num

/-- `λ₀ = 1.107 ≥ (1 − 2/log X₀)⁻¹`. -/
noncomputable def lam0 : ℝ := 1.107

theorem log_succ_sub_le {t : ℕ} (ht : 1 ≤ t) :
    Real.log ((t : ℝ) + 1) - Real.log t ≤ 1 / t := by
  rw [log_succ_sub_log ht]; exact log_one_add_inv_le t ht

/-- The step of Lemma 7(d). -/
theorem inv_log_sq_le_step {t : ℕ} (ht : X0 ≤ t) :
    1 / Real.log t ^ 2 ≤ lam0 * (((t : ℝ) + 1) / Real.log ((t : ℝ) + 1) ^ 2 - t / Real.log t ^ 2) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by unfold X0 at ht; omega : 0 < t)
  have hX : (10 ^ 9 : ℝ) ≤ t := by exact_mod_cast (show 10 ^ 9 ≤ t by simpa [X0] using ht)
  set a := Real.log (t : ℝ)
  set b := Real.log ((t : ℝ) + 1)
  have ha : 20.72 ≤ a := log_X0_ge.trans (Real.log_le_log (by norm_num [X0]) (by exact_mod_cast ht))
  have hab : a ≤ b := Real.log_le_log htpos (by linarith)
  have hε : b - a ≤ 1 / t := log_succ_sub_le (by unfold X0 at ht; omega)
  have hε' : b - a ≤ 1 / 10 ^ 9 := hε.trans (one_div_le_one_div_of_le (by norm_num) hX)
  have htε : (t : ℝ) * (b - a) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε htpos.le
    rwa [mul_one_div_cancel htpos.ne'] at this
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  -- `(t+1)/b² − t/a² ≥ (a² − a − b)/(a² b²)`
  have h1 : (a ^ 2 - a - b) / (a ^ 2 * b ^ 2) ≤ ((t : ℝ) + 1) / b ^ 2 - t / a ^ 2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), mul_comm (b ^ 2) (a ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right htε (by linarith : (0 : ℝ) ≤ b + a)]
  -- `b² ≤ λ₀ (a² − a − b)`
  have h2 : b ^ 2 ≤ lam0 * (a ^ 2 - a - b) := by
    unfold lam0
    have hε0 : 0 ≤ b - a := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 20.72) (by linarith : (0 : ℝ) ≤ a - 20.72),
      mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ a)]
  have hpos : 0 < a ^ 2 - a - b := by nlinarith
  calc 1 / a ^ 2 ≤ lam0 * ((a ^ 2 - a - b) / (a ^ 2 * b ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul,
          div_le_iff₀ (by positivity)]
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by unfold lam0; norm_num)

/-- **Lemma 7(d)** (discrete): `∑_{X₀ ≤ t < u} 1/log² t ≤ λ₀ u/log² u`. -/
theorem sum_inv_log_sq_le {u : ℕ} (hu : X0 ≤ u) :
    ∑ t ∈ Ico X0 u, 1 / Real.log t ^ 2 ≤ lam0 * u / Real.log u ^ 2 := by
  induction u, hu using Nat.le_induction with
  | base => simp; unfold lam0; positivity
  | succ u hu ih =>
    rw [sum_Ico_succ_top hu]
    have := inv_log_sq_le_step hu
    push_cast
    have e : lam0 * ((u : ℝ) + 1) / Real.log ((u : ℝ) + 1) ^ 2 =
        lam0 * u / Real.log u ^ 2 + lam0 * (((u : ℝ) + 1) / Real.log ((u : ℝ) + 1) ^ 2 -
          u / Real.log u ^ 2) := by ring
    rw [e]; linarith

/-- The step of Lemma 7(e). -/
theorem inv_log_le_step {t : ℕ} (ht : Real.exp 5 ≤ t) :
    1 / Real.log t ≤ ((t : ℝ) + 1) / (Real.log ((t : ℝ) + 1) - 2) - t / (Real.log t - 2) := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le (Real.exp_pos 5) ht
  have ht1 : 1 ≤ t := by exact_mod_cast (show (1 : ℝ) ≤ t by
    have : (1 : ℝ) ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
    linarith)
  set a := Real.log (t : ℝ)
  set b := Real.log ((t : ℝ) + 1)
  have ha : 5 ≤ a := by
    rw [show (5 : ℝ) = Real.log (Real.exp 5) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 5) ht
  have hab : a ≤ b := Real.log_le_log htpos (by linarith)
  have hε : b - a ≤ 1 / t := log_succ_sub_le ht1
  have htε : (t : ℝ) * (b - a) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε htpos.le
    rwa [mul_one_div_cancel htpos.ne'] at this
  -- `(a − 2)(b − a) ≤ 1`: since `a ≤ t − 1` and `t (b − a) ≤ 1`
  have hat : a ≤ t := by have := Real.log_le_sub_one_of_pos htpos; linarith
  have h3 : (a - 2) * (b - a) ≤ 1 := by
    have : (a - 2) * (b - a) ≤ t * (b - a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left htε (by linarith : (0 : ℝ) ≤ a)]

/-- **Lemma 7(e)** (discrete): `∑_{a ≤ t < b} 1/log t ≤ b/(log b − 2) − a/(log a − 2)`. -/
theorem sum_inv_log_le {a b : ℕ} (ha : Real.exp 5 ≤ a) (hab : a ≤ b) :
    ∑ t ∈ Ico a b, 1 / Real.log t ≤ b / (Real.log b - 2) - a / (Real.log a - 2) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb]
    have hb' : Real.exp 5 ≤ b := ha.trans (by exact_mod_cast hb)
    have := inv_log_le_step hb'
    push_cast
    linarith

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.Misc

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Lemma 7(c) of the note: the range `(6·10⁵, 10⁹)`

El Marraki's inequality with (M) and Lemma 7(a) give `|m(n)| ≤ 3c_M/√n + (log n)/n` for
`33 ≤ n ≤ 10⁹`. Instead of the note's monotonicity argument, `(6·10⁵, 10⁹]` is cut into the
intervals `[600001, 679297]`, `[679297, 1605044]`, `[1605044, 10⁹]`, and on each `[a, b]` the
bound `log(b+1) (3c_M/√a + (log b)/a) ≤ 0.03` is checked by `decide +kernel`.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open Finset Real

theorem msum_le_range2 (h : Inputs) {n : ℕ} (h1 : 33 ≤ n) (h2 : n ≤ X0) :
    |msum n| ≤ 3 * cM / Real.sqrt n + Real.log n / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hEM := el_marraki (x := n) (by omega)
  have hM := abs_M_le_sqrt h h1 h2
  have hS := S_le h h1 (by omega)
  have h33 := S33_le
  have hs32 : (5.656 : ℝ) ≤ Real.sqrt 32 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsn1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by
    exact_mod_cast Nat.sub_le n 1)
  have hS' : S n ≤ 2 * cM * Real.sqrt n := by unfold cM at *; nlinarith
  have e1 : cM * Real.sqrt n / n = cM / Real.sqrt n := by
    rw [div_eq_div_iff hn.ne' hs.ne', mul_assoc, hsq]
  have e2 : 2 * cM * Real.sqrt n / n = 2 * cM / Real.sqrt n := by
    rw [div_eq_div_iff hn.ne' hs.ne', mul_assoc, hsq]
  calc |msum n| ≤ |M n| / n + S n / n + Real.log n / n := hEM
    _ ≤ cM * Real.sqrt n / n + 2 * cM * Real.sqrt n / n + Real.log n / n := by gcongr
    _ = 3 * cM / Real.sqrt n + Real.log n / n := by rw [e1, e2]; ring

/-- The check of one interval `[a, b]`. -/
def r2ok (a b : ℕ) : Bool :=
  decide (LogCert.logHi ((b : ℚ) + 1) * (3 * (571 / 1000) / LogCert.sqrtLo a +
    LogCert.logHi b / a) ≤ 3 / 100) && decide (0 < LogCert.sqrtLo a) && decide (1 ≤ a) && decide (a ≤ b)

theorem r2_1 : r2ok 600001 679297 = true := by decide +kernel
theorem r2_2 : r2ok 679297 1605044 = true := by decide +kernel
theorem r2_3 : r2ok 1605044 1000000000 = true := by decide +kernel

theorem r2ok_sound (h : Inputs) {a b : ℕ} (hab : r2ok a b = true) {n : ℕ} (hna : a ≤ n) (hnb : n ≤ b)
    (h33 : 33 ≤ n) (hX : n ≤ X0) : |msum n| * Real.log (n + 1) ≤ 0.03 := by
  simp only [r2ok, Bool.and_eq_true, decide_eq_true_eq] at hab
  obtain ⟨⟨⟨hchk, hs0⟩, ha1⟩, _⟩ := hab
  have hchk' := (Rat.cast_le (K := ℝ)).mpr hchk
  push_cast at hchk'
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hm := msum_le_range2 h h33 hX
  have hsa : (LogCert.sqrtLo a : ℝ) ≤ Real.sqrt a := by
    have := LogCert.sqrtLo_le (a : ℚ); push_cast at this; exact this
  have hsa0 : (0 : ℝ) < LogCert.sqrtLo a := by exact_mod_cast hs0
  have hsn : Real.sqrt a ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hna)
  have hlb : Real.log n ≤ LogCert.logHi b := by
    have := LogCert.le_logHi (q := (b : ℚ)) (by exact_mod_cast (by omega : 0 < b))
    push_cast at this
    exact (Real.log_le_log hn (by exact_mod_cast hnb)).trans this
  have hlb1 : Real.log ((n : ℝ) + 1) ≤ LogCert.logHi ((b : ℚ) + 1) := by
    have := LogCert.le_logHi (q := (b : ℚ) + 1) (by positivity)
    push_cast at this
    exact (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ b + 1))).trans this
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hcM : cM = 571 / 1000 := by unfold cM; norm_num
  have hb1 : 3 * cM / Real.sqrt n ≤ 3 * (571 / 1000) / LogCert.sqrtLo a := by
    rw [hcM]; gcongr; linarith
  have hb2 : Real.log n / n ≤ LogCert.logHi b / a := by
    gcongr
    linarith
  have hpos : 0 ≤ 3 * cM / Real.sqrt n + Real.log n / n := by unfold cM; positivity
  calc |msum n| * Real.log (n + 1) ≤ (3 * cM / Real.sqrt n + Real.log n / n) * Real.log (n + 1) :=
        mul_le_mul_of_nonneg_right hm hlog1
    _ ≤ (3 * (571 / 1000) / LogCert.sqrtLo a + LogCert.logHi b / a) *
          LogCert.logHi ((b : ℚ) + 1) := by
        apply mul_le_mul (by linarith) hlb1 hlog1
        have : (0 : ℝ) ≤ (LogCert.logHi b : ℝ) := le_trans hlog0 hlb
        positivity
    _ ≤ 0.03 := by rw [mul_comm]; norm_num at hchk' ⊢; linarith

/-- Lemma 7(c): `|m(n)| log(n + 1) ≤ 0.03` for `6·10⁵ < n < 10⁹`. -/
theorem range2 (h : Inputs) {n : ℕ} (h1 : 6 * 10 ^ 5 < n) (h2 : n < X0) :
    |msum n| * Real.log (n + 1) ≤ 0.03 := by
  have hX : n ≤ X0 := h2.le
  by_cases ha : n ≤ 679297
  · exact r2ok_sound h r2_1 (by omega) ha (by omega) hX
  by_cases hb : n ≤ 1605044
  · exact r2ok_sound h r2_2 (by omega) hb (by omega) hX
  · exact r2ok_sound h r2_3 (by omega) (by unfold X0 at hX; omega) (by omega) hX

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.Range2

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Lemma 4 of the note: bounds for `ρ`

`ρ(⌊v⌋) = (ψ(v) − v) + {v}`, so `|ρ(⌊v⌋)| ≤ |ψ(v) − v| + 1`; at natural `n`, `ρ(n) = ψ(n) − n`.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open Real

/-- `C₅ = 0.0077629`. -/
noncomputable def C5 : ℝ := 0.0077629

theorem exp22_le : Real.exp 22 ≤ 10 ^ 10 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 22 = Real.exp 1 ^ 22 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 22 ≤ (2.7182818286 : ℝ) ^ 22 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 22
    _ ≤ 10 ^ 10 := by norm_num

theorem rho_floor_eq (v : ℝ) : ρ ⌊v⌋₊ = (Chebyshev.psi v - v) + (v - ⌊v⌋₊) := by
  rw [ρ_eq_psi, ← Chebyshev.psi_eq_psi_coe_floor]; ring

theorem abs_rho_floor_le {v : ℝ} (hv : 0 ≤ v) : |ρ ⌊v⌋₊| ≤ |Chebyshev.psi v - v| + 1 := by
  rw [rho_floor_eq]
  have h1 := Nat.floor_le hv
  have h2 := Nat.lt_floor_add_one v
  calc |Chebyshev.psi v - v + (v - ⌊v⌋₊)| ≤ |Chebyshev.psi v - v| + |v - ⌊v⌋₊| := abs_add_le _ _
    _ ≤ |Chebyshev.psi v - v| + 1 := by
      gcongr; rw [abs_le]; constructor <;> linarith

/-- Lemma 4 with (P), real argument. -/
theorem rho_P (h : Inputs) {v : ℝ} (h1 : 1500 ≤ v) (h2 : v ≤ 10 ^ 10) :
    |ρ ⌊v⌋₊| ≤ 0.8 * Real.sqrt v + 1 := by
  have := h.P v h1 h2
  have := abs_rho_floor_le (v := v) (by linarith)
  norm_num at *; linarith

/-- Lemma 4 with (P), natural argument. -/
theorem rho_P_nat (h : Inputs) {n : ℕ} (h1 : 1500 ≤ n) (h2 : n ≤ 10 ^ 10) :
    |ρ n| ≤ 0.8 * Real.sqrt n := by
  have := h.P n (by exact_mod_cast h1) (by exact_mod_cast h2)
  rw [ρ_eq_psi]; norm_num at *; linarith

/-- Lemma 4 with (S), real argument. -/
theorem rho_S (h : Inputs) {v : ℝ} (h1 : Real.exp 22 ≤ v) :
    |ρ ⌊v⌋₊| ≤ C5 * v / Real.log v + 1 := by
  have := h.S v h1
  have := abs_rho_floor_le (v := v) (le_trans (Real.exp_pos 22).le h1)
  simp only [C5]; linarith

/-- Lemma 4 with (S), natural argument. -/
theorem rho_S_nat (h : Inputs) {n : ℕ} (h1 : Real.exp 22 ≤ n) :
    |ρ n| ≤ C5 * n / Real.log n := by
  have := h.S n h1
  rw [ρ_eq_psi]; simp only [C5]; linarith

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.Rho

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Lemma 6 of the note: the weights `a_k = |Λ(k) − 1|`

* (a) `A(n) = ∑_{2 ≤ k ≤ n} a_k ≤ 2(n − 1)` for all `n ≥ 1`: by (L) for `n ≤ 2²⁰`, and beyond from
  the pointwise bound `|λ − 1| ≤ 1 + λ(1 − 2/log n)` (`0 ≤ λ ≤ log n`, `log n ≥ 1`), which gives
  `A(n) ≤ (n − 1) + (1 − 2/log n) ψ(n)`, with (P) and (S). This replaces the note's count of prime
  powers.
* (b) For `g ≥ 0` non-increasing on `[2, K]`: `∑_{2 ≤ k ≤ K} a_k g(k) ≤ 2 ∑_{2 ≤ k ≤ K} g(k)`.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open ArithmeticFunction Finset Real

/-- `A(n) = ∑_{2 ≤ k ≤ n} |Λ(k) − 1|`. -/
noncomputable def A (n : ℕ) : ℝ := ∑ k ∈ Icc 2 n, |Λ k - 1|

theorem psi_nat_eq (n : ℕ) : Chebyshev.psi n = ∑ k ∈ Icc 2 n, Λ k := by
  rw [Chebyshev.psi, Nat.floor_natCast, ← Icc_one_eq_Ioc_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n), sum_insert (by simp)]
  simp

theorem abs_sub_one_le {lam L : ℝ} (h0 : 0 ≤ lam) (hL : lam ≤ L) (hL1 : 1 ≤ L) :
    |lam - 1| ≤ 1 + lam * (1 - 2 / L) := by
  have hLpos : 0 < L := by linarith
  rcases le_or_gt 1 lam with h | h
  · rw [abs_of_nonneg (by linarith)]
    have : lam * (2 / L) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hLpos]; linarith
    nlinarith
  · rw [abs_of_neg (by linarith)]
    have : lam * (2 / L) ≤ 2 * lam := by
      rw [mul_div_assoc', div_le_iff₀ hLpos]; nlinarith
    nlinarith

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  rw [this]
  have := Real.log_le_sub_one_of_pos hs
  linarith

theorem two_le_log {x : ℝ} (hx : 8 ≤ x) : 2 ≤ Real.log x := by
  rw [show (2 : ℝ) = Real.log (Real.exp 2) by rw [Real.log_exp]]
  apply Real.log_le_log (Real.exp_pos 2)
  have : Real.exp 2 ≤ 2.7182818286 ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
  have h2 : (2.7182818286 : ℝ) ^ 2 ≤ 8 := by norm_num
  linarith

/-- **Lemma 6(a)**. -/
theorem A_le (h : Inputs) {n : ℕ} (hn : 1 ≤ n) : A n ≤ 2 * ((n : ℝ) - 1) := by
  by_cases hsmall : n ≤ 2 ^ 20
  · exact h.W n hn hsmall
  push Not at hsmall
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hLpos : 0 < L := by linarith
  -- pointwise bound
  have hA : A n ≤ ((n : ℝ) - 1) + (1 - 2 / L) * Chebyshev.psi n := by
    rw [psi_nat_eq, A, mul_sum]
    have hcard : ((n : ℝ) - 1) = ∑ k ∈ Icc 2 n, (1 : ℝ) := by
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcard, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    have h0 := vonMangoldt_nonneg (n := k)
    have h1 : Λ k ≤ L := (vonMangoldt_le_log).trans
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk2))
    have := abs_sub_one_le h0 h1 hL1
    linarith
  have hfac : 0 ≤ 1 - 2 / L ∨ 1 - 2 / L < 0 := le_or_gt _ _
  by_cases hmid : n ≤ 10 ^ 10
  · -- (P): `ψ(n) ≤ n + 0.8 √n`
    have hP := h.P n (by exact_mod_cast (by omega : 1500 ≤ n)) (by exact_mod_cast hmid)
    have hpsi : Chebyshev.psi n ≤ n + 4 / 5 * Real.sqrt n := by
      have := (abs_le.1 hP).2; linarith
    have hs : (1024 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) hnpos.le]
      have : (2 ^ 20 : ℝ) < n := by exact_mod_cast hsmall
      norm_num at this ⊢; linarith
    have hLs : L ≤ 2 * Real.sqrt n := log_le_two_sqrt hnpos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    have hpsi0 : 0 ≤ Chebyshev.psi n := Chebyshev.psi_nonneg _
    -- `2n/L ≥ √n ≥ 0.8√n + 1`
    have key : (4 / 5 * Real.sqrt n + 1) * L ≤ 2 * n := by nlinarith
    have hL2 : 2 ≤ L := two_le_log (by exact_mod_cast (by omega : 8 ≤ n))
    have hf0 : 0 ≤ 1 - 2 / L := by rw [sub_nonneg, div_le_one hLpos]; exact hL2
    have : (1 - 2 / L) * Chebyshev.psi n ≤ (1 - 2 / L) * (n + 4 / 5 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hpsi hf0
    have e : (1 - 2 / L) * (n + 4 / 5 * Real.sqrt n) =
        n + 4 / 5 * Real.sqrt n - 2 * n / L - 2 * (4 / 5 * Real.sqrt n) / L := by
      field_simp; ring
    have h2 : 4 / 5 * Real.sqrt n + 1 ≤ 2 * n / L := by rw [le_div_iff₀ hLpos]; exact key
    have h3 : 0 ≤ 2 * (4 / 5 * Real.sqrt n) / L := by positivity
    linarith
  · -- (S): `ψ(n) < n + C₅ n/log n`
    push Not at hmid
    have hS := h.S n (le_trans exp22_le (by exact_mod_cast hmid.le))
    have hpsi : Chebyshev.psi n ≤ n + 0.0077629 * n / L := by
      have := (abs_lt.1 hS).2; linarith
    have hLn : L ≤ n := by
      have := Real.log_le_sub_one_of_pos hnpos; linarith
    have hL2 : 2 ≤ L := two_le_log (by exact_mod_cast (by omega : 8 ≤ n))
    have hf0 : 0 ≤ 1 - 2 / L := by rw [sub_nonneg, div_le_one hLpos]; exact hL2
    have : (1 - 2 / L) * Chebyshev.psi n ≤ (1 - 2 / L) * (n + 0.0077629 * n / L) :=
      mul_le_mul_of_nonneg_left hpsi hf0
    have e : (1 - 2 / L) * (n + 0.0077629 * n / L) =
        n - (2 - 0.0077629) * n / L - 2 * (0.0077629 * n / L) / L := by
      field_simp; ring
    have h2 : 1 ≤ (2 - 0.0077629) * n / L := by
      rw [le_div_iff₀ hLpos]; nlinarith
    have h3 : 0 ≤ 2 * (0.0077629 * n / L) / L := by positivity
    linarith

theorem Icc_one_eq_insert {K : ℕ} (hK : 1 ≤ K) : Icc 1 K = insert 1 (Icc 2 K) := by
  ext k; simp only [mem_Icc, mem_insert]; omega

/-- **Lemma 6(b)**. -/
theorem sum_weight_le (h : Inputs) {K : ℕ} (g : ℕ → ℝ)
    (hg : ∀ k, 2 ≤ k → k < K → g (k + 1) ≤ g k) (hgK : 0 ≤ g K) :
    ∑ k ∈ Icc 2 K, |Λ k - 1| * g k ≤ 2 * ∑ k ∈ Icc 2 K, g k := by
  rcases Nat.lt_or_ge K 2 with hK | hK
  · rw [Icc_eq_empty (by omega)]; simp
  set f : ℕ → ℝ := fun k => if 2 ≤ k then |Λ k - 1| else 0 with hf
  set f' : ℕ → ℝ := fun k => if 2 ≤ k then 2 else 0 with hf'
  set g' : ℕ → ℝ := fun k => if 2 ≤ k then g k else g 2 with hg'
  have hsplit : ∀ (u : ℕ → ℝ), (∀ k, k < 2 → u k = 0) →
      ∑ k ∈ Icc 1 K, u k = ∑ k ∈ Icc 2 K, u k := by
    intro u hu
    rw [Icc_one_eq_insert (by omega : 1 ≤ K), sum_insert (by simp), hu 1 (by omega), zero_add]
  have hpart : ∀ i, 1 ≤ i → i ≤ K → ∑ k ∈ Icc 1 i, f k ≤ ∑ k ∈ Icc 1 i, f' k := by
    intro i hi1 hi2
    have e1 : ∑ k ∈ Icc 1 i, f k = A i := by
      rw [A]
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i; simp [hf]
      rw [Icc_one_eq_insert (by omega : 1 ≤ i), sum_insert (by simp)]
      simp only [hf, show ¬ (2 ≤ 1) by omega, if_false, zero_add]
      exact sum_congr rfl fun k hk => by rw [if_pos (mem_Icc.1 hk).1]
    have e2 : ∑ k ∈ Icc 1 i, f' k = 2 * ((i : ℝ) - 1) := by
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i; simp [hf']
      rw [Icc_one_eq_insert (by omega : 1 ≤ i), sum_insert (by simp)]
      simp only [hf', show ¬ (2 ≤ 1) by omega, if_false, zero_add]
      rw [sum_congr rfl fun k hk => if_pos (mem_Icc.1 hk).1]
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1, e2]; exact A_le h hi1
  have hcmp := abel_compare f f' g' K hpart (by
    intro i hi1 hi2
    simp only [hg']
    rcases Nat.lt_or_ge i 2 with hi | hi
    · have : i = 1 := by omega
      subst this; simp
    · rw [if_pos (by omega), if_pos hi]; exact hg i hi hi2) (by simp only [hg']; rw [if_pos hK]; exact hgK)
  rw [hsplit (fun k => f k * g' k) (fun k hk => by simp [hf, show ¬ 2 ≤ k by omega]),
    hsplit (fun k => f' k * g' k) (fun k hk => by simp [hf', show ¬ 2 ≤ k by omega])] at hcmp
  have e1 : ∑ k ∈ Icc 2 K, f k * g' k = ∑ k ∈ Icc 2 K, |Λ k - 1| * g k :=
    sum_congr rfl fun k hk => by simp [hf, hg', (mem_Icc.1 hk).1]
  have e2 : ∑ k ∈ Icc 2 K, f' k * g' k = 2 * ∑ k ∈ Icc 2 K, g k := by
    rw [mul_sum]; exact sum_congr rfl fun k hk => by simp [hf', hg', (mem_Icc.1 hk).1]
  rw [e1, e2] at hcmp
  exact hcmp

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.Weights


