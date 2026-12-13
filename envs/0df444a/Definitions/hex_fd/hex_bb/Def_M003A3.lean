-- Prove2me | Definitions.hex_fd.hex_bb.Def_M003A3
-- name    : M003A3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T12:58:59.716652+00:00
-- url     : https://prove2.me/theorems/fdbb812f-57fa-5a81-a422-7fa964ecf9d6
-- title:
--   RSBounds mobius003 port M003A3
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. RS chain base: M003A3
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_69.hex_90.Def_M003A1
import Definitions.hex_85.hex_b8.Def_M003A2
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# §4 of the note: the range of the cells

`D_end = 306985·10⁶⁴ ≥ e¹⁶⁰` is the right end of the last of the 208 cells, and
`D_mid = 942467·10⁵³ ≈ e^{135.79}` is the left end of cell 173.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

/-- The right end of the last cell, `≥ e¹⁶⁰`. -/
def Dend : ℕ := 306985 * 10 ^ 64

/-- The left end of cell 173, `≤ D_end^{0.85}`. -/
def Dmid : ℕ := 942467 * 10 ^ 53

/-- What the 208 cells deliver: the profile bounds `ν̄ = 0.017` on `[X₀, D_end)` and
`ν_∞ = 0.014` on `[D_mid, D_end)` (hypotheses of Proposition 10), and the theorem itself on
`[X₀, D_end)` (Corollary 9 and outcome (iii)). -/
structure CellsResult : Prop where
  nuBar : ∀ n : ℕ, X0 ≤ n → n < Dend → |N n| ≤ 0.017 * n
  nuInf : ∀ n : ℕ, Dmid ≤ n → n < Dend → |N n| ≤ 0.014 * n
  mBound : ∀ n : ℕ, X0 ≤ n → n < Dend → |msum n| * Real.log (n + 1) ≤ 0.03


end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.CellsDefs

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Auxiliary results for §5 of the note

* monotonicity of `t/log t`, `t/log² t` and `(log t)/t`, by elementary inequalities;
* the bound (4) of the note for `|M(u)|` beyond `D_mid`;
* the sums `∑_{2 ≤ k ≤ Y} 1/(k log(D/k)) ≤ log(log D/log(D/Y))` and
  `∑_{2 ≤ k ≤ Y} 1/(k log²(D/k)) ≤ 1/log(D/Y) − 1/log D`, by telescoping.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open ArithmeticFunction Finset Real

/-! ### Monotonicity -/

theorem one_le_log_of {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
  exact Real.log_le_log (Real.exp_pos 1) hx

/-- `a/log a ≤ b/log b` for `e ≤ a ≤ b`. -/
theorem div_log_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hla := one_le_log_of ha
  have hlb := one_le_log_of (ha.trans hab)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : Real.log b ≤ Real.log a + (b / a - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at this; linarith
  have h2 : a * Real.log b ≤ a * Real.log a + (b - a) := by
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ ha0.ne', mul_one] at this; linarith
  nlinarith

/-- `a/log² a ≤ b/log² b` for `e² ≤ a ≤ b`. -/
theorem div_log_sq_mono {a b : ℝ} (ha : Real.exp 2 ≤ a) (hab : a ≤ b) :
    a / Real.log a ^ 2 ≤ b / Real.log b ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hla : 2 ≤ Real.log a := by
    rw [show (2 : ℝ) = Real.log (Real.exp 2) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 2) ha
  set s := Real.log (b / a) with hs
  have hs0 : 0 ≤ s := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  have hlb : Real.log b = Real.log a + s := by
    rw [hs, Real.log_div hb0.ne' ha0.ne']; ring
  have hr : b / a = Real.exp s := by rw [hs, Real.exp_log (div_pos hb0 ha0)]
  have hexp := Real.quadratic_le_exp_of_nonneg hs0
  -- `(1 + s/log a)² ≤ (1 + s/2)² ≤ e^s = b/a`
  have hla0 : 0 < Real.log a := by linarith
  have key : (Real.log a + s) ^ 2 ≤ Real.log a ^ 2 * (b / a) := by
    rw [hr]
    have h1 : (Real.log a + s) ^ 2 = Real.log a ^ 2 * (1 + s / Real.log a) ^ 2 := by
      field_simp
    have h2 : (1 + s / Real.log a) ^ 2 ≤ (1 + s / 2) ^ 2 := by
      have : s / Real.log a ≤ s / 2 := div_le_div_of_nonneg_left hs0 (by norm_num) hla
      have : 0 ≤ s / Real.log a := div_nonneg hs0 hla0.le
      nlinarith
    have h3 : (1 + s / 2) ^ 2 ≤ Real.exp s := by nlinarith
    rw [h1]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by rw [hlb]; positivity), hlb]
  have := mul_le_mul_of_nonneg_left key ha0.le
  calc a * (Real.log a + s) ^ 2 ≤ a * (Real.log a ^ 2 * (b / a)) := this
    _ = b * Real.log a ^ 2 := by field_simp

/-- `log y/y ≤ log x/x` for `e ≤ x ≤ y`. -/
theorem log_div_anti {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlx := one_le_log_of hx
  rw [div_le_div_iff₀ hy0 hx0]
  have h1 : Real.log y ≤ Real.log x + (y / x - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at this; linarith
  have h2 : x * Real.log y ≤ x * Real.log x + (y - x) := by
    have := mul_le_mul_of_nonneg_left h1 hx0.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one] at this; linarith
  nlinarith

/-! ### The bound for `|M|` used beyond `D_mid` -/

/-- A form of the note's (4): for `X₀ ≤ u ≤ D`, `|M(u)| ≤ C₀ + |N(u)|/log u + ν̄ λ₀ u/log² u`
(with `C₀ ≤ 1743`), given `|N| ≤ ν̄` on `[X₀, D)`. The note's (4) then inserts `|N(u)| ≤ ν_∞ u`. -/
theorem M_tail (h : Inputs) {D : ℕ} (hN : ∀ t : ℕ, X0 ≤ t → t < D → |N t| ≤ 0.017 * t)
    {u : ℕ} (hu1 : X0 ≤ u) (hu2 : u ≤ D) :
    |M u| ≤ C0B + |N u| / Real.log u + 0.017 * lam0 * u / Real.log u ^ 2 := by
  have h1 := abs_M_le_of_N hu1
  have hC := abs_C0_le_C0B h
  have h2 : Iint X0 u ≤ 0.017 * ∑ t ∈ Ico X0 u, 1 / Real.log t ^ 2 := by
    unfold Iint
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := mem_Ico.1 ht
    have ht2' : 2 ≤ t := by unfold X0 at ht1; omega
    have hd := inv_log_sub_nonneg ht2'
    have hb := hN t ht1 (lt_of_lt_of_le ht2 hu2)
    have hm := mul_inv_log_sub_le ht2'
    calc |N t| * (1 / Real.log t - 1 / Real.log (t + 1)) ≤ 0.017 * t * (1 / Real.log t - 1 / Real.log (t + 1)) :=
          mul_le_mul_of_nonneg_right hb hd
      _ = 0.017 * (t * (1 / Real.log t - 1 / Real.log (t + 1))) := by ring
      _ ≤ 0.017 * (1 / Real.log t ^ 2) := by gcongr
  have h3 := sum_inv_log_sq_le hu1
  have : 0.017 * ∑ t ∈ Ico X0 u, 1 / Real.log t ^ 2 ≤ 0.017 * (lam0 * u / Real.log u ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have e : 0.017 * (lam0 * u / Real.log u ^ 2) = 0.017 * lam0 * u / Real.log u ^ 2 := by ring
  linarith

/-! ### Two sums over `k` -/

theorem log_one_add_ge {v : ℝ} (hv : 0 ≤ v) : 2 * v / (2 + v) ≤ Real.log (1 + v) := by
  set t : ℝ := v / (2 + v)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hs := LogCert.hasSum_atanh ht0 ht1
  have := sum_le_hasSum (range 1) (fun k _ => by positivity) hs
  simp at this
  have e : (1 + t) / (1 - t) = 1 + v := by simp only [t]; field_simp; ring
  rw [e] at this
  calc 2 * v / (2 + v) = 2 * t := by simp only [t]; ring
    _ ≤ _ := by linarith

/-- `log(k/(k−1)) ≥ 2/(2k−1)` and `≤ 1/(k−1)`. -/
theorem log_k_bounds {k : ℕ} (hk : 2 ≤ k) :
    2 / (2 * (k : ℝ) - 1) ≤ Real.log k - Real.log ((k : ℝ) - 1) ∧
      Real.log k - Real.log ((k : ℝ) - 1) ≤ 1 / ((k : ℝ) - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have e2 : (((k - 1 : ℕ) : ℝ) + 1) = k := by rw [e1]; ring
  have hlog := log_succ_sub_log (n := k - 1) hk1
  rw [e2, e1] at hlog
  rw [hlog]
  constructor
  · have := two_div_le_log (k - 1) hk1
    rw [e1] at this
    calc 2 / (2 * (k : ℝ) - 1) = 2 / (2 * ((k : ℝ) - 1) + 1) := by ring_nf
      _ ≤ _ := this
  · have := log_one_add_inv_le (k - 1) hk1
    rw [e1] at this; exact this

/-- The step for `∑ 1/(k log(D/k))`. -/
theorem inv_klog_le {D : ℝ} {k : ℕ} (hk : 2 ≤ k) (hD : (k : ℝ) < D)
    (hB : 2 ≤ Real.log (D / k)) :
    1 / (k * Real.log (D / k)) ≤
      Real.log (Real.log (D / ((k : ℝ) - 1))) - Real.log (Real.log (D / k)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hDpos : 0 < D := by linarith
  set B := Real.log (D / k)
  set Δ := Real.log k - Real.log ((k : ℝ) - 1)
  obtain ⟨hΔ1, hΔ2⟩ := log_k_bounds hk
  have hA : Real.log (D / ((k : ℝ) - 1)) = B + Δ := by
    simp only [B, Δ]
    rw [Real.log_div hDpos.ne' (by linarith), Real.log_div hDpos.ne' (by linarith)]; ring
  have hB0 : 0 < B := by linarith
  have hΔ0 : 0 ≤ Δ := le_trans (div_nonneg (by norm_num) (by linarith)) hΔ1
  rw [hA, ← Real.log_div (by linarith) hB0.ne']
  have e : (B + Δ) / B = 1 + Δ / B := by field_simp
  rw [e]
  have h1 := log_one_add_ge (div_nonneg hΔ0 hB0.le)
  refine le_trans ?_ h1
  -- `1/(kB) ≤ 2(Δ/B)/(2 + Δ/B) = 2Δ/(2B + Δ)`
  have e2 : 2 * (Δ / B) / (2 + Δ / B) = 2 * Δ / (2 * B + Δ) := by field_simp
  rw [e2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  -- `2B + Δ ≤ 2 k B Δ`
  have hkΔ : 1 / (2 * (k : ℝ) - 1) ≤ k * Δ - 1 := by
    have := mul_le_mul_of_nonneg_left hΔ1 (by positivity : (0 : ℝ) ≤ k)
    have hk2 : (2 : ℝ) * k - 1 ≠ 0 := by linarith
    have e3 : (k : ℝ) * (2 / (2 * k - 1)) - 1 = 1 / (2 * k - 1) := by
      rw [eq_div_iff hk2, sub_mul, mul_assoc, div_mul_cancel₀ _ hk2]; ring
    linarith
  have hΔ3 : Δ ≤ 2 * B / (2 * (k : ℝ) - 1) := by
    refine hΔ2.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have : Δ ≤ 2 * B * (k * Δ - 1) := by
    calc Δ ≤ 2 * B / (2 * (k : ℝ) - 1) := hΔ3
      _ = 2 * B * (1 / (2 * (k : ℝ) - 1)) := by ring
      _ ≤ 2 * B * (k * Δ - 1) := by gcongr
  nlinarith

/-- The step for `∑ 1/(k log²(D/k))`. -/
theorem inv_klog_sq_le {D : ℝ} {k : ℕ} (hk : 2 ≤ k) (hD : (k : ℝ) < D)
    (hB : 4 ≤ Real.log (D / k)) :
    1 / (k * Real.log (D / k) ^ 2) ≤ 1 / Real.log (D / k) - 1 / Real.log (D / ((k : ℝ) - 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hDpos : 0 < D := by linarith
  set B := Real.log (D / k)
  set Δ := Real.log k - Real.log ((k : ℝ) - 1)
  obtain ⟨hΔ1, hΔ2⟩ := log_k_bounds hk
  have hA : Real.log (D / ((k : ℝ) - 1)) = B + Δ := by
    simp only [B, Δ]
    rw [Real.log_div hDpos.ne' (by linarith), Real.log_div hDpos.ne' (by linarith)]; ring
  have hB0 : 0 < B := by linarith
  have hΔ0 : 0 ≤ Δ := le_trans (div_nonneg (by norm_num) (by linarith)) hΔ1
  rw [hA, div_sub_div _ _ hB0.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
  have hkΔ : 1 / (2 * (k : ℝ) - 1) ≤ k * Δ - 1 := by
    have := mul_le_mul_of_nonneg_left hΔ1 (by positivity : (0 : ℝ) ≤ k)
    have hk2 : (2 : ℝ) * k - 1 ≠ 0 := by linarith
    have e3 : (k : ℝ) * (2 / (2 * k - 1)) - 1 = 1 / (2 * k - 1) := by
      rw [eq_div_iff hk2, sub_mul, mul_assoc, div_mul_cancel₀ _ hk2]; ring
    linarith
  have hΔ3 : Δ ≤ B / (2 * (k : ℝ) - 1) := by
    refine hΔ2.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have : Δ ≤ B * (k * Δ - 1) := by
    calc Δ ≤ B / (2 * (k : ℝ) - 1) := hΔ3
      _ = B * (1 / (2 * (k : ℝ) - 1)) := by ring
      _ ≤ B * (k * Δ - 1) := by gcongr
  nlinarith

/-- `∑_{2 ≤ k ≤ Y} 1/(k log(D/k)) ≤ log log D − log log(D/Y)`. -/
theorem sum_inv_klog_le {D : ℝ} {Y : ℕ} (hY : 2 ≤ Y) (hYD : (Y : ℝ) < D)
    (hB : 4 ≤ Real.log (D / Y)) :
    ∑ k ∈ Icc 2 Y, 1 / (k * Real.log (D / k)) ≤
      Real.log (Real.log D) - Real.log (Real.log (D / Y)) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    have := inv_klog_le (D := D) (k := 2) le_rfl (by exact_mod_cast hYD) (by linarith)
    norm_num at this ⊢; exact this
  | succ Y hY ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hYD' : (Y : ℝ) < D := by push_cast at hYD; linarith
    have hDpos : 0 < D := by linarith [(by exact_mod_cast (by omega : 0 < Y) : (0 : ℝ) < Y)]
    have hBY : 4 ≤ Real.log (D / Y) := by
      refine hB.trans (Real.log_le_log (by positivity) ?_)
      apply div_le_div_of_nonneg_left hDpos.le (by exact_mod_cast (by omega : 0 < Y)); push_cast; linarith
    have := inv_klog_le (D := D) (k := Y + 1) (by omega) hYD (by linarith)
    push_cast at this ⊢
    rw [add_sub_cancel_right] at this
    linarith [ih hYD' hBY]

/-- `∑_{2 ≤ k ≤ Y} 1/(k log²(D/k)) ≤ 1/log(D/Y) − 1/log D`. -/
theorem sum_inv_klog_sq_le {D : ℝ} {Y : ℕ} (hY : 2 ≤ Y) (hYD : (Y : ℝ) < D)
    (hB : 4 ≤ Real.log (D / Y)) :
    ∑ k ∈ Icc 2 Y, 1 / (k * Real.log (D / k) ^ 2) ≤ 1 / Real.log (D / Y) - 1 / Real.log D := by
  induction Y, hY using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    have := inv_klog_sq_le (D := D) (k := 2) le_rfl (by exact_mod_cast hYD) hB
    norm_num at this ⊢; exact this
  | succ Y hY ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hYD' : (Y : ℝ) < D := by push_cast at hYD; linarith
    have hDpos : 0 < D := by linarith [(by exact_mod_cast (by omega : 0 < Y) : (0 : ℝ) < Y)]
    have hBY : 4 ≤ Real.log (D / Y) := by
      refine hB.trans (Real.log_le_log (by positivity) ?_)
      apply div_le_div_of_nonneg_left hDpos.le (by exact_mod_cast (by omega : 0 < Y)); push_cast; linarith
    have := inv_klog_sq_le (D := D) (k := Y + 1) (by omega) hYD hB
    push_cast at this ⊢
    rw [add_sub_cancel_right] at this
    linarith [ih hYD' hBY]

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.TailAux

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Proposition 8, step 1: the `k`-sum and the term `ρ(y) M(D/y)`

The `k`-sum `∑_{2 ≤ k ≤ y} |Λ(k) − 1| |M(D/k)|` is cut into blocks `(α, β]` whose endpoints are
checkpoints of `ghTable` (or `1`). On a block, every `u = ⌊D/k⌋` lies in
`[⌊D₋ / β⌋, ⌊(D₊ − 1) / max(α+1, 2)⌋]`; there `|M(u)| ≤ c_M √u` if `u ≤ X₀` (by (M)), and
`|M(u)| ≤ η u` with `η` the largest `η_r` of an earlier cell meeting that range if `u > X₀`.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open ArithmeticFunction Finset Real

/-! ### The table -/

/-- Enclosures `(gLo, gHi, hLo, hHi)` of `G(N)`, `H(N)` in units of `10⁻⁶`, at `N = 1` and at the
checkpoints of `ghTable`. -/
def ghLookup (N : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if N = 1 then some (0, 0, 0, 0) else
  match LambdaInputs.ghTable.find? (fun r => r.N == N) with
  | some r => some (r.gLo, r.gHi, r.hLo, r.hHi)
  | none => none

theorem G_one : LambdaInputs.G 1 = 0 := by simp [LambdaInputs.G]
theorem H_one : LambdaInputs.H 1 = 0 := by simp [LambdaInputs.H]

theorem ghLookup_sound (h : Inputs) {N gl gh hl hh : ℕ}
    (hL : ghLookup N = some (gl, gh, hl, hh)) :
    (gl : ℝ) / 10 ^ 6 ≤ LambdaInputs.G N ∧ LambdaInputs.G N ≤ (gh : ℝ) / 10 ^ 6 ∧
      (hl : ℝ) / 10 ^ 6 ≤ LambdaInputs.H N ∧ LambdaInputs.H N ≤ (hh : ℝ) / 10 ^ 6 := by
  unfold ghLookup at hL
  split_ifs at hL with h1
  · subst h1
    simp only [Option.some.injEq, Prod.mk.injEq] at hL
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hL
    simp [G_one, H_one]
  · split at hL
    · rename_i r hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hL
      have hmem := List.mem_of_find?_eq_some hr
      have hN : r.N = N := by
        have := List.find?_some hr; simpa using this
      have := h.GH r hmem
      rw [hN] at this
      exact this
    · simp at hL

/-- `G(β) − G(α) = ∑_{α < k ≤ β} a_k/k`. -/
theorem G_sub {α β : ℕ} (h1 : 1 ≤ α) (h2 : α ≤ β) :
    LambdaInputs.G β - LambdaInputs.G α = ∑ k ∈ Ioc α β, |Λ k - 1| / k := by
  unfold LambdaInputs.G
  have e : ∀ n, Icc 2 n = Ioc 1 n := fun n => by ext; simp; omega
  rw [e, e, ← sum_Ioc_consecutive _ h1 h2]; ring

theorem H_sub {α β : ℕ} (h1 : 1 ≤ α) (h2 : α ≤ β) :
    LambdaInputs.H β - LambdaInputs.H α = ∑ k ∈ Ioc α β, |Λ k - 1| / Real.sqrt k := by
  unfold LambdaInputs.H
  have e : ∀ n, Icc 2 n = Ioc 1 n := fun n => by ext; simp; omega
  rw [e, e, ← sum_Ioc_consecutive _ h1 h2]; ring

/-! ### The profile of earlier cells -/

/-- An earlier cell: `(D_r, D_{r+1}, η_r)`. -/
abbrev CellRec := ℕ × ℕ × ℚ

/-- The largest `η_r` over the cells meeting `[lo, hi]` (and `0`). The list is newest first, so
the scan stops at the first cell ending at or below `lo`. -/
def etaMax : List CellRec → ℕ → ℕ → ℚ
  | [], _, _ => 0
  | (a, b, e) :: rest, lo, hi =>
    if b ≤ lo then 0 else if a ≤ hi then max e (etaMax rest lo hi) else etaMax rest lo hi

/-- The earlier cells cover `[X₀, D)`, satisfy their bound for `M`, and are listed newest first. -/
def ProfileOK (prev : List CellRec) (D : ℕ) : Prop :=
  (∀ c ∈ prev, ∀ u : ℕ, c.1 ≤ u → u < c.2.1 → |M u| ≤ (c.2.2 : ℝ) * u) ∧
  (∀ u : ℕ, X0 ≤ u → u < D → ∃ c ∈ prev, c.1 ≤ u ∧ u < c.2.1) ∧
  prev.Pairwise (fun x z => z.2.1 ≤ x.1) ∧ (∀ c ∈ prev, c.1 ≤ c.2.1)

theorem etaMax_nonneg : ∀ (prev : List CellRec) (lo hi : ℕ), 0 ≤ etaMax prev lo hi
  | [], _, _ => le_rfl
  | (a, b, e) :: rest, lo, hi => by
    unfold etaMax
    split_ifs
    · exact le_rfl
    · exact le_max_of_le_right (etaMax_nonneg rest lo hi)
    · exact etaMax_nonneg rest lo hi

theorem etaMax_ge : ∀ (prev : List CellRec) (lo hi : ℕ),
    prev.Pairwise (fun x z => z.2.1 ≤ x.1) → (∀ c ∈ prev, c.1 ≤ c.2.1) →
    ∀ (c : CellRec), c ∈ prev → c.1 ≤ hi → lo < c.2.1 → c.2.2 ≤ etaMax prev lo hi
  | [], _, _, _, _, _, hc, _, _ => by simp at hc
  | (a, b, e) :: rest, lo, hi, hpw, hwf, c, hc, h1, h2 => by
    unfold etaMax
    rw [List.pairwise_cons] at hpw
    have hab : a ≤ b := hwf (a, b, e) List.mem_cons_self
    rcases List.mem_cons.1 hc with rfl | hc'
    · rw [if_neg (by simp only at h2; omega), if_pos h1]; exact le_max_left _ _
    · have hcb : c.2.1 ≤ a := hpw.1 c hc'
      have := etaMax_ge rest lo hi hpw.2 (fun d hd => hwf d (List.mem_cons_of_mem _ hd)) c hc' h1 h2
      split_ifs with hb
      · exfalso; omega
      · exact le_max_of_le_right this
      · exact this

theorem M_le_etaMax {prev : List CellRec} {D : ℕ} (hP : ProfileOK prev D) {lo hi u : ℕ}
    (hlo : lo ≤ u) (hhi : u ≤ hi) (hX : X0 ≤ u) (hD : u < D) :
    |M u| ≤ (etaMax prev lo hi : ℝ) * u := by
  obtain ⟨c, hc, h1, h2⟩ := hP.2.1 u hX hD
  have hb := hP.1 c hc u h1 h2
  have hge := etaMax_ge prev lo hi hP.2.2.1 hP.2.2.2 c hc (le_trans h1 hhi) (lt_of_le_of_lt hlo h2)
  calc |M u| ≤ (c.2.2 : ℝ) * u := hb
    _ ≤ (etaMax prev lo hi : ℝ) * u := by gcongr

/-! ### One block -/

/-- `c_M` as a rational. -/
def cMq : ℚ := 571 / 1000

theorem cM_eq : cM = (cMq : ℝ) := by unfold cM cMq; norm_num

/-- The bound for one block `(α, β]`, divided by `D`. -/
def blockW (prev : List CellRec) (Dlo Dhi : ℕ) (sD : ℚ) (α β : ℕ) : Option ℚ :=
  match ghLookup α, ghLookup β with
  | some (glα, _, hlα, _), some (_, ghβ, _, hhβ) =>
    some ((if Dlo / β ≤ X0 then cMq * (((hhβ : ℚ) - hlα) / 10 ^ 6) / sD else 0) +
      (if X0 < (Dhi - 1) / max (α + 1) 2 then
        etaMax prev (max (Dlo / β) (X0 + 1)) ((Dhi - 1) / max (α + 1) 2) * (((ghβ : ℚ) - glα) / 10 ^ 6)
      else 0))
  | _, _ => none

theorem sqrt_div_le {D k : ℕ} (hk : 0 < k) : Real.sqrt ((D / k : ℕ) : ℝ) ≤ Real.sqrt D / Real.sqrt k := by
  rw [← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ k)]
  exact Real.sqrt_le_sqrt Nat.cast_div_le

theorem block_bound (h : Inputs) {prev : List CellRec} {Dlo Dhi D α β : ℕ} {sD w : ℚ}
    (hP : ProfileOK prev Dlo) (hX0 : X0 ≤ Dlo) (h2D : Dhi ≤ 2 * Dlo)
    (hβ33 : 33 * β ≤ Dlo) (hα : 1 ≤ α) (hαβ : α < β)
    (hD1 : Dlo ≤ D) (hD2 : D < Dhi) (hsD0 : 0 < sD) (hsD : (sD : ℝ) ≤ Real.sqrt Dlo)
    (hw : blockW prev Dlo Dhi sD α β = some w) :
    ∑ k ∈ Ioc α β, |Λ k - 1| * |M (D / k)| ≤ D * (w : ℝ) := by
  unfold blockW at hw
  split at hw
  · rename_i glα _x1 hlα _x2 _x3 ghβ _x4 hhβ hα' hβ'
    simp only [Option.some.injEq] at hw
    subst hw
    obtain ⟨hGα, -, hHα, -⟩ := ghLookup_sound h hα'
    obtain ⟨-, hGβ, -, hHβ⟩ := ghLookup_sound h hβ'
    set lo := Dlo / β
    set hi := (Dhi - 1) / max (α + 1) 2
    set ηs := etaMax prev (max lo (X0 + 1)) hi
    have hηs0 : (0 : ℝ) ≤ ηs := by exact_mod_cast etaMax_nonneg _ _ _
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < D)
    have hDlopos : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
    have hsDlo : 0 < Real.sqrt Dlo := Real.sqrt_pos.2 hDlopos
    have hsDD : Real.sqrt Dlo ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD1)
    have hsqD : Real.sqrt (D : ℝ) * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
    set fLo : ℝ := if lo ≤ X0 then 1 else 0
    set fHi : ℝ := if X0 < hi then 1 else 0
    have hfLo0 : 0 ≤ fLo := by simp only [fLo]; split_ifs <;> norm_num
    have hfHi0 : 0 ≤ fHi := by simp only [fHi]; split_ifs <;> norm_num
    -- the per-`k` bound
    have hpt : ∀ k ∈ Ioc α β, |Λ k - 1| * |M (D / k)| ≤
        D * (fLo * (cM * (|Λ k - 1| / Real.sqrt k) / Real.sqrt Dlo) + fHi * (ηs * (|Λ k - 1| / k))) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_Ioc.1 hk
      have hkpos : 0 < k := by omega
      have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
      have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk'
      have ha0 : 0 ≤ |Λ k - 1| := abs_nonneg _
      set u := D / k with hu
      have hulo : lo ≤ u := Nat.div_le_div hD1 hk2 (by omega)
      have huhi : u ≤ hi := Nat.div_le_div (by omega) (by omega) (by omega)
      have hu33 : 33 ≤ u := le_trans ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith)) hulo
      have huDlo : u < Dlo := by
        have : u ≤ D / 2 := Nat.div_le_div_left (by omega) (by omega)
        omega
      have hureal : (u : ℝ) ≤ D / k := by rw [hu]; exact Nat.cast_div_le
      rcases le_or_gt u X0 with hX | hX
      · -- `(M)` applies
        have hfLo : fLo = 1 := by simp only [fLo]; rw [if_pos (le_trans hulo hX)]
        have hM := abs_M_le_sqrt h hu33 hX
        have hsu := sqrt_div_le (D := D) hkpos
        rw [← hu] at hsu
        have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
        have h1 : |Λ k - 1| * |M u| ≤ |Λ k - 1| * (cM * (Real.sqrt D / Real.sqrt k)) :=
          mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_left hsu hcM)) ha0
        have h2 : |Λ k - 1| * (cM * (Real.sqrt D / Real.sqrt k)) ≤
            D * (cM * (|Λ k - 1| / Real.sqrt k) / Real.sqrt Dlo) := by
          rw [show D * (cM * (|Λ k - 1| / Real.sqrt k) / Real.sqrt Dlo) =
            |Λ k - 1| * (cM * ((D / Real.sqrt Dlo) / Real.sqrt k)) by ring]
          gcongr
          rw [le_div_iff₀ hsDlo]
          nlinarith
        have h3 : 0 ≤ D * (fHi * (ηs * (|Λ k - 1| / k))) := by positivity
        rw [hfLo, one_mul]
        nlinarith
      · -- an earlier cell
        have hfHi : fHi = 1 := by simp only [fHi]; rw [if_pos (lt_of_lt_of_le hX huhi)]
        have hM := M_le_etaMax hP (lo := max lo (X0 + 1)) (hi := hi) (max_le hulo hX) huhi hX.le huDlo
        have h1 : |Λ k - 1| * |M u| ≤ |Λ k - 1| * (ηs * (D / k)) :=
          mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_left hureal hηs0)) ha0
        have h2 : |Λ k - 1| * (ηs * (D / k)) = D * (ηs * (|Λ k - 1| / k)) := by ring
        have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
        have h3 : 0 ≤ D * (fLo * (cM * (|Λ k - 1| / Real.sqrt k) / Real.sqrt Dlo)) := by positivity
        rw [hfHi, one_mul]
        linarith
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← mul_sum, ← mul_sum,
      ← H_sub hα hαβ.le, ← G_sub hα hαβ.le]
    apply mul_le_mul_of_nonneg_left _ hDpos.le
    have hHd : LambdaInputs.H β - LambdaInputs.H α ≤ ((hhβ : ℝ) - hlα) / 10 ^ 6 := by
      rw [sub_div]; linarith
    have hGd : LambdaInputs.G β - LambdaInputs.G α ≤ ((ghβ : ℝ) - glα) / 10 ^ 6 := by
      rw [sub_div]; linarith
    have hHd0 : 0 ≤ LambdaInputs.H β - LambdaInputs.H α := by
      rw [H_sub hα hαβ.le]; exact sum_nonneg fun k _ => by positivity
    have hGd0 : 0 ≤ LambdaInputs.G β - LambdaInputs.G α := by
      rw [G_sub hα hαβ.le]; exact sum_nonneg fun k _ => by positivity
    have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
    have hsD0' : (0 : ℝ) < sD := by exact_mod_cast hsD0
    rw [Rat.cast_add]
    apply add_le_add
    · simp only [fLo]
      split_ifs
      · push_cast
        rw [one_mul, ← cM_eq]
        calc cM * (LambdaInputs.H β - LambdaInputs.H α) / Real.sqrt Dlo
            ≤ cM * (((hhβ : ℝ) - hlα) / 10 ^ 6) / Real.sqrt Dlo := by gcongr
          _ ≤ cM * (((hhβ : ℝ) - hlα) / 10 ^ 6) / sD := by
            apply div_le_div_of_nonneg_left _ hsD0' hsD
            exact mul_nonneg hcM (le_trans hHd0 hHd)
      · simp
    · simp only [fHi]
      split_ifs
      · push_cast
        rw [one_mul]; gcongr
      · simp
  · simp at hw

/-! ### The whole `k`-sum -/

/-- The bound for the blocks `(α, b₁], (b₁, b₂], …`, divided by `D`; it also checks
`α < b₁ < b₂ < …` and `33 b ≤ D_-`. -/
def ksumW (prev : List CellRec) (Dlo Dhi : ℕ) (sD : ℚ) : ℕ → List ℕ → Option ℚ
  | _, [] => some 0
  | α, β :: rest =>
    match blockW prev Dlo Dhi sD α β, ksumW prev Dlo Dhi sD β rest with
    | some w, some r => if α < β ∧ 33 * β ≤ Dlo then some (w + r) else none
    | _, _ => none

/-- The right end of the blocks. -/
def endOf : ℕ → List ℕ → ℕ
  | α, [] => α
  | _, β :: rest => endOf β rest

theorem le_endOf : ∀ (α : ℕ) (bs : List ℕ) (K : ℚ) (prev : List CellRec) (Dlo Dhi : ℕ) (sD : ℚ),
    ksumW prev Dlo Dhi sD α bs = some K → α ≤ endOf α bs
  | _, [], _, _, _, _, _, _ => le_rfl
  | α, β :: rest, K, prev, Dlo, Dhi, sD, hK => by
    unfold ksumW at hK
    split at hK
    · rename_i w r _ hr
      split_ifs at hK with hc
      exact le_trans hc.1.le (le_endOf β rest r prev Dlo Dhi sD hr)
    · simp at hK

theorem ksum_bound (h : Inputs) {prev : List CellRec} {Dlo Dhi D : ℕ} {sD : ℚ}
    (hP : ProfileOK prev Dlo) (hX0 : X0 ≤ Dlo) (h2D : Dhi ≤ 2 * Dlo)
    (hD1 : Dlo ≤ D) (hD2 : D < Dhi) (hsD0 : 0 < sD) (hsD : (sD : ℝ) ≤ Real.sqrt Dlo) :
    ∀ (α : ℕ) (bs : List ℕ) (K : ℚ), 1 ≤ α → ksumW prev Dlo Dhi sD α bs = some K →
      ∑ k ∈ Ioc α (endOf α bs), |Λ k - 1| * |M (D / k)| ≤ D * (K : ℝ)
  | α, [], K, _, hK => by
    simp only [ksumW, Option.some.injEq] at hK; subst hK; simp [endOf]
  | α, β :: rest, K, hα, hK => by
    unfold ksumW at hK
    split at hK
    · rename_i w r hw hr
      split_ifs at hK with hc
      simp only [Option.some.injEq] at hK
      subst hK
      have h1 := block_bound h hP hX0 h2D hc.2 hα hc.1 hD1 hD2 hsD0 hsD hw
      have h2 := ksum_bound h hP hX0 h2D hD1 hD2 hsD0 hsD β rest r (by omega) hr
      have hle := le_endOf β rest r prev Dlo Dhi sD hr
      simp only [endOf]
      rw [← sum_Ioc_consecutive _ hc.1.le hle]
      push_cast
      linarith
    · simp at hK

/-! ### The term `ρ(y) M(D/y)` -/

/-- The bound for `|ρ(y) M(D/y)|`, divided by `D`. -/
def rhoW (prev : List CellRec) (Dlo Dhi y : ℕ) (sD sy : ℚ) : ℚ :=
  (if Dlo / y ≤ X0 then 4 / 5 * cMq / sD else 0) +
    (if X0 < (Dhi - 1) / y then 4 / 5 * etaMax prev (max (Dlo / y) (X0 + 1)) ((Dhi - 1) / y) / sy
    else 0)

theorem rho_y_bound (h : Inputs) {prev : List CellRec} {Dlo Dhi D y : ℕ} {sD sy : ℚ}
    (hP : ProfileOK prev Dlo) (hX0 : X0 ≤ Dlo) (h2D : Dhi ≤ 2 * Dlo)
    (hy1 : 1500 ≤ y) (hy2 : y ≤ 2 ^ 20) (hy33 : 33 * y ≤ Dlo)
    (hD1 : Dlo ≤ D) (hD2 : D < Dhi)
    (hsD0 : 0 < sD) (hsD : (sD : ℝ) ≤ Real.sqrt Dlo) (hsy0 : 0 < sy) (hsy : (sy : ℝ) ≤ Real.sqrt y) :
    |ρ y| * |M (D / y)| ≤ D * (rhoW prev Dlo Dhi y sD sy : ℝ) := by
  have hρ := rho_P_nat h hy1 (by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < D)
  have hDlopos : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
  have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hsy' : 0 < Real.sqrt y := Real.sqrt_pos.2 hypos
  have hsDlo : 0 < Real.sqrt Dlo := Real.sqrt_pos.2 hDlopos
  have hsDD : Real.sqrt Dlo ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD1)
  have hsqD : Real.sqrt (D : ℝ) * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
  have hsqy : Real.sqrt (y : ℝ) * Real.sqrt y = y := Real.mul_self_sqrt hypos.le
  set u := D / y with hu
  set lo := Dlo / y
  set hi := (Dhi - 1) / y
  set ηs := etaMax prev (max lo (X0 + 1)) hi
  have hηs0 : (0 : ℝ) ≤ ηs := by exact_mod_cast etaMax_nonneg _ _ _
  have hulo : lo ≤ u := Nat.div_le_div_right hD1
  have huhi : u ≤ hi := Nat.div_le_div_right (by omega)
  have hu33 : 33 ≤ u := le_trans ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith)) hulo
  have huDlo : u < Dlo := by
    have : u ≤ D / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hureal : (u : ℝ) ≤ D / y := by rw [hu]; exact Nat.cast_div_le
  have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
  have hsD0' : (0 : ℝ) < sD := by exact_mod_cast hsD0
  have hsy0' : (0 : ℝ) < sy := by exact_mod_cast hsy0
  have hA' : (0 : ℝ) ≤ ((if lo ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) : ℝ) := by
    split_ifs
    · push_cast; exact div_nonneg (by unfold cMq; norm_num) hsD0'.le
    · simp
  have hB' : (0 : ℝ) ≤ ((if X0 < hi then 4 / 5 * ηs / sy else 0 : ℚ) : ℝ) := by
    split_ifs
    · push_cast; positivity
    · simp
  unfold rhoW
  rw [Rat.cast_add]
  rcases le_or_gt u X0 with hX | hX
  · have hM := abs_M_le_sqrt h hu33 hX
    have hsu := sqrt_div_le (D := D) (k := y) (by omega)
    rw [← hu] at hsu
    have hlo : lo ≤ X0 := le_trans hulo hX
    have hAv : ((if lo ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) : ℝ) = 4 / 5 * cM / sD := by
      rw [if_pos hlo, cM_eq]; push_cast; ring
    rw [hAv] at hA'
    rw [show (if Dlo / y ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) =
      (if lo ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) from rfl, hAv]
    have h1 : |ρ y| * |M u| ≤ 0.8 * Real.sqrt y * (cM * (Real.sqrt D / Real.sqrt y)) :=
      mul_le_mul hρ (hM.trans (mul_le_mul_of_nonneg_left hsu hcM)) (abs_nonneg _) (by positivity)
    have h2 : 0.8 * Real.sqrt y * (cM * (Real.sqrt D / Real.sqrt y)) = 0.8 * cM * Real.sqrt D := by
      field_simp
    have h3 : 0.8 * cM * Real.sqrt D ≤ D * (4 / 5 * cM / sD) := by
      rw [mul_div_assoc', le_div_iff₀ hsD0']
      have : Real.sqrt D * sD ≤ D := by
        calc Real.sqrt D * sD ≤ Real.sqrt D * Real.sqrt D :=
              mul_le_mul_of_nonneg_left (hsD.trans hsDD) (Real.sqrt_nonneg _)
          _ = D := hsqD
      nlinarith
    have : (0 : ℝ) ≤ D * ((if X0 < hi then 4 / 5 * ηs / sy else 0 : ℚ) : ℝ) := by positivity
    nlinarith
  · have hhi : X0 < hi := lt_of_lt_of_le hX huhi
    have hBv : ((if X0 < hi then 4 / 5 * ηs / sy else 0 : ℚ) : ℝ) = 4 / 5 * ηs / sy := by
      rw [if_pos hhi]; push_cast; ring
    rw [show (if X0 < (Dhi - 1) / y then 4 / 5 * etaMax prev (max (Dlo / y) (X0 + 1)) ((Dhi - 1) / y) / sy else 0 : ℚ) =
      (if X0 < hi then 4 / 5 * ηs / sy else 0 : ℚ) from rfl, hBv]
    have hM := M_le_etaMax hP (lo := max lo (X0 + 1)) (hi := hi) (max_le hulo hX) huhi hX.le huDlo
    have h1 : |ρ y| * |M u| ≤ 0.8 * Real.sqrt y * (ηs * (D / y)) :=
      mul_le_mul hρ (hM.trans (mul_le_mul_of_nonneg_left hureal hηs0)) (abs_nonneg _) (by positivity)
    have e : Real.sqrt (y : ℝ) * (1 / y) = 1 / Real.sqrt y := by
      rw [mul_one_div, div_eq_div_iff hypos.ne' hsy'.ne', one_mul, hsqy]
    have h2 : 0.8 * Real.sqrt y * (ηs * (D / y)) = D * (4 / 5 * ηs / Real.sqrt y) := by
      have : 0.8 * Real.sqrt y * (ηs * (D / y)) = 0.8 * ηs * D * (Real.sqrt (y : ℝ) * (1 / y)) := by ring
      rw [this, e]; ring
    have h3 : D * (4 / 5 * (ηs : ℝ) / Real.sqrt y) ≤ D * (4 / 5 * ηs / sy) := by
      gcongr
    have : (0 : ℝ) ≤ D * ((if lo ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) : ℝ) := by positivity
    nlinarith

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.KSum

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Lemma 5(c) of the note, with the computation (q)

`κ log i + 0.96 ≤ Q₁(i) ≤ κ log i + 1.17` for every natural `i ≥ 1`.

* For `i ≤ T = 10⁴` this is the computation (q): `μ²(n)` for `n ≤ 10⁴` by trial division, `Q₁`
  accumulated with outward rounding to multiples of `10⁻¹⁵`, and the bound checked on 53 blocks
  `(a, b]` via `Q₁(a+1) − κ log b ≤ Q₁(i) − κ log i ≤ Q₁(b) − κ log(a+1)`. The whole check is
  `qcheck = true`, proved by `decide +kernel`.
* For `i > T`, Lemma 5(a) gives `|E(i) − E(T)| ≤ 8/√T + 3/T + κ/T < 0.0804` for
  `E = Q₁ − κ log`, and the computation gives `E(T) ∈ [1.0441, 1.0443]`.

The note's (c) concerns the real variable and has the range `[0.578, 1.166]`. The discrete Lemma 5(d)
only needs integers: there the values for `i ≤ 10⁴` lie in `[0.9905, 1.1655]` (minimum at `i = 4`,
maximum at `i = 3`), and those for `i > 10⁴` in `[0.963, 1.125]`.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius

/-! ### Squarefree test by trial division -/

/-- `true` iff no `e ≥ d` with `e² ≤ n` has `e² ∣ n` (with fuel). -/
def noSqDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d * d)
  | f + 1, d => if n < d * d then true else if n % (d * d) = 0 then false else noSqDivFrom n f (d + 1)

/-- The squarefree test. -/
def sqf (n : ℕ) : Bool := noSqDivFrom n n 2

theorem noSqDivFrom_true {n : ℕ} : ∀ (f d : ℕ), noSqDivFrom n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → ¬ (e * e ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d h e hde he
    simp only [noSqDivFrom, decide_eq_true_eq] at h
    have : d * d ≤ e * e := Nat.mul_le_mul hde hde
    omega
  | succ f ih =>
    intro d h e hde he hdiv
    simp only [noSqDivFrom] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases eq_or_lt_of_le hde with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h e hlt he hdiv

theorem noSqDivFrom_false {n : ℕ} : ∀ (f d : ℕ), n < (d + f) * (d + f) →
    noSqDivFrom n f d = false → ∃ e, d ≤ e ∧ e * e ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d hfd h
    simp only [noSqDivFrom, decide_eq_false_iff_not, not_lt] at h
    simp at hfd; omega
  | succ f ih =>
    intro d hfd h
    simp only [noSqDivFrom] at h
    split_ifs at h with h1 h2
    · exact ⟨d, le_rfl, Nat.dvd_of_mod_eq_zero h2⟩
    · obtain ⟨e, he, hdiv⟩ := ih (d + 1) (by rw [show d + 1 + f = d + (f + 1) by ring]; exact hfd) h
      exact ⟨e, by omega, hdiv⟩

theorem sqf_iff {n : ℕ} (hn : 1 ≤ n) : sqf n = true ↔ Squarefree n := by
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdiv
    have hp2 := hp.two_le
    have hle : p * p ≤ n := Nat.le_of_dvd (by omega) hdiv
    exact noSqDivFrom_true n 2 h p hp2 hle hdiv
  · intro h
    by_contra hc
    have hf : sqf n = false := by simpa using hc
    obtain ⟨e, he, hdiv⟩ := noSqDivFrom_false n 2 (by nlinarith) hf
    have := h e hdiv
    rw [Nat.isUnit_iff] at this
    omega

theorem moebius_sq_eq_sqf {n : ℕ} (hn : 1 ≤ n) :
    (μ n : ℝ) ^ 2 = if sqf n then 1 else 0 := by
  by_cases h : sqf n = true
  · rw [if_pos h]
    have := moebius_sq_eq_one_of_squarefree ((sqf_iff hn).1 h)
    exact_mod_cast this
  · rw [if_neg h]
    have : ¬ Squarefree n := fun hs => h ((sqf_iff hn).2 hs)
    rw [moebius_eq_zero_of_not_squarefree this]; simp

/-! ### `Q₁` with outward rounding -/

/-- The scale `10¹⁵` of the rounded partial sums of `Q₁`. -/
def qB : ℕ := 10 ^ 15

/-- Add the terms `n+1, …, n+c` of `Q₁` to `(lo, hi)`, rounding outward. -/
def q1acc : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, lo, hi, 0 => (lo, hi)
  | n, lo, hi, c + 1 =>
    if sqf (n + 1) then q1acc (n + 1) (lo + qB / (n + 1)) (hi + (qB + n) / (n + 1)) c
    else q1acc (n + 1) lo hi c

theorem Q1_mono {a b : ℕ} (hab : a ≤ b) : Q1 a ≤ Q1 b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [Q1_succ]
    have : 0 ≤ (μ (b + 1) : ℝ) ^ 2 / (b + 1) := by positivity
    linarith

theorem q1acc_sound : ∀ (c n lo hi : ℕ), (lo : ℝ) ≤ qB * Q1 n → (qB : ℝ) * Q1 n ≤ hi →
    ((q1acc n lo hi c).1 : ℝ) ≤ qB * Q1 (n + c) ∧ (qB : ℝ) * Q1 (n + c) ≤ (q1acc n lo hi c).2 := by
  intro c
  induction c with
  | zero => intro n lo hi h1 h2; simp only [q1acc, add_zero]; exact ⟨h1, h2⟩
  | succ c ih =>
    intro n lo hi h1 h2
    rw [show n + (c + 1) = (n + 1) + c by ring]
    have hm : 1 ≤ n + 1 := by omega
    have hQ := Q1_succ n
    rw [moebius_sq_eq_sqf hm] at hQ
    simp only [q1acc]
    split_ifs with hs
    · apply ih
      · rw [hQ, if_pos hs]
        have : ((qB / (n + 1) : ℕ) : ℝ) ≤ (qB : ℝ) / (n + 1) := by
          have := Nat.cast_div_le (α := ℝ) (m := qB) (n := n + 1); exact_mod_cast this
        push_cast
        have e : (qB : ℝ) * (Q1 n + 1 / ((n : ℝ) + 1)) = qB * Q1 n + qB / (n + 1) := by ring
        rw [e]; linarith
      · rw [hQ, if_pos hs]
        have hdiv : qB ≤ (qB + n) / (n + 1) * (n + 1) := by
          have h1 := Nat.div_add_mod (qB + n) (n + 1)
          have h2 := Nat.mod_lt (qB + n) (show n + 1 > 0 by omega)
          nlinarith
        have : (qB : ℝ) / (n + 1) ≤ (((qB + n) / (n + 1) : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; exact_mod_cast hdiv
        push_cast
        have e : (qB : ℝ) * (Q1 n + 1 / ((n : ℝ) + 1)) = qB * Q1 n + qB / (n + 1) := by ring
        rw [e]; push_cast at this; linarith
    · apply ih
      · rw [hQ, if_neg hs]; simpa using h1
      · rw [hQ, if_neg hs]; simpa using h2

/-! ### The block check -/

/-- `κ ∈ [kLo, kHi]`. -/
def kLo : ℚ := 6079267 / 10 ^ 7
def kHi : ℚ := 6079274 / 10 ^ 7
/-- The range of `Q₁(i) − κ log i` at integers `i ≥ 1`. -/
def eLoQ : ℚ := 96 / 100
def eHiQ : ℚ := 117 / 100
/-- The enclosure of `E(10⁴) = Q₁(10⁴) − κ log 10⁴`. -/
def ETlo : ℚ := 10441 / 10 ^ 4
def EThi : ℚ := 10443 / 10 ^ 4

/-- The test for the block `(a, b]`, from `lo₁ ≤ 10¹⁵ Q₁(a+1)` and `10¹⁵ Q₁(b) ≤ hi_b`. -/
def blockOk (a b lo1 hiB : ℕ) : Bool :=
  decide (eLoQ ≤ (lo1 : ℚ) / qB - kHi * LogCert.logHi b) &&
    decide ((hiB : ℚ) / qB - kLo * LogCert.logLo (a + 1) ≤ eHiQ)

/-- The check (q) over consecutive blocks. -/
def checkBlocks : ℕ → ℕ → ℕ → List ℕ → Bool
  | a, lo, hi, [] =>
    decide (a = 10 ^ 4) && decide (ETlo ≤ (lo : ℚ) / qB - kHi * LogCert.logHi a) &&
      decide ((hi : ℚ) / qB - kLo * LogCert.logLo a ≤ EThi)
  | a, lo, hi, b :: rest =>
    decide (a < b) &&
      blockOk a b (q1acc a lo hi 1).1 (q1acc (a + 1) (q1acc a lo hi 1).1 (q1acc a lo hi 1).2 (b - (a + 1))).2 &&
      checkBlocks b (q1acc (a + 1) (q1acc a lo hi 1).1 (q1acc a lo hi 1).2 (b - (a + 1))).1
        (q1acc (a + 1) (q1acc a lo hi 1).1 (q1acc a lo hi 1).2 (b - (a + 1))).2 rest

/-- The 53 block endpoints. -/
def qblocks : List ℕ := [1,2,4,5,6,9,11,13,16,20,24,28,32,37,45,54,62,71,82,96,113,134,154,177,201,231,269,311,358,411,471,545,628,723,834,963,1102,1262,1451,1668,1922,2203,2527,2903,3326,3823,4387,5037,5789,6638,7623,8748,10000]

set_option maxRecDepth 100000 in
/-- **The computation (q)**. -/
theorem qcheck : checkBlocks 0 0 0 qblocks = true := by decide +kernel

theorem κ_mem : (kLo : ℝ) ≤ κ ∧ κ ≤ (kHi : ℝ) := by
  constructor
  · have := κ_lo; simp only [kLo]; push_cast; linarith
  · have := κ_hi; simp only [kHi]; push_cast; linarith

theorem checkBlocks_sound : ∀ (bs : List ℕ) (a lo hi : ℕ), checkBlocks a lo hi bs = true →
    (lo : ℝ) ≤ qB * Q1 a → (qB : ℝ) * Q1 a ≤ hi →
    (∀ i : ℕ, a < i → i ≤ 10 ^ 4 →
      (eLoQ : ℝ) ≤ Q1 i - κ * Real.log i ∧ Q1 i - κ * Real.log i ≤ eHiQ) ∧
    ((ETlo : ℝ) ≤ Q1 (10 ^ 4) - κ * Real.log (10 ^ 4 : ℕ) ∧
      Q1 (10 ^ 4) - κ * Real.log (10 ^ 4 : ℕ) ≤ EThi) := by
  have hqB : (0 : ℝ) < qB := by norm_num [qB]
  obtain ⟨hk1, hk2⟩ := κ_mem
  have hk0 : (0 : ℝ) ≤ kLo := by norm_num [kLo]
  intro bs
  induction bs with
  | nil =>
    intro a lo hi h h1 h2
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hlo⟩, hhi⟩ := h
    subst ha
    refine ⟨fun i hi1 hi2 => by omega, ?_, ?_⟩
    · have hl := LogCert.le_logHi (q := (10 ^ 4 : ℕ)) (by norm_num)
      have hlog : 0 ≤ Real.log ((10 ^ 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
      have hlo' := (Rat.cast_le (K := ℝ)).mpr hlo
      push_cast at hlo'
      have : (lo : ℝ) / qB ≤ Q1 (10 ^ 4) := by rw [div_le_iff₀ hqB]; linarith
      push_cast at hl hlog hlo' ⊢
      nlinarith
    · have hl := LogCert.logLo_le (q := (10 ^ 4 : ℕ)) (by norm_num)
      have hlog : 0 ≤ Real.log ((10 ^ 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
      have hhi' := (Rat.cast_le (K := ℝ)).mpr hhi
      push_cast at hhi'
      have : Q1 (10 ^ 4) ≤ (hi : ℝ) / qB := by rw [le_div_iff₀ hqB]; linarith
      push_cast at hl hlog hhi' ⊢
      nlinarith
  | cons b rest ih =>
    intro a lo hi h h1 h2
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hblk⟩, hrest⟩ := h
    set p1 := q1acc a lo hi 1 with hp1
    set p2 := q1acc (a + 1) p1.1 p1.2 (b - (a + 1)) with hp2
    have s1 := q1acc_sound 1 a lo hi h1 h2
    rw [← hp1] at s1
    have s2 := q1acc_sound (b - (a + 1)) (a + 1) p1.1 p1.2 s1.1 s1.2
    rw [← hp2, show a + 1 + (b - (a + 1)) = b by omega] at s2
    have hrec := ih b p2.1 p2.2 hrest s2.1 s2.2
    refine ⟨fun i hi1 hi2 => ?_, hrec.2⟩
    by_cases hib : i ≤ b
    · simp only [blockOk, Bool.and_eq_true, decide_eq_true_eq] at hblk
      obtain ⟨hb1, hb2⟩ := hblk
      have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      have hlogi : 0 ≤ Real.log i := Real.log_nonneg hi0
      constructor
      · have hQ : (p1.1 : ℝ) / qB ≤ Q1 i := by
          rw [div_le_iff₀ hqB]
          have := Q1_mono (show a + 1 ≤ i by omega)
          nlinarith
        have hlb : Real.log i ≤ LogCert.logHi b := by
          have := LogCert.le_logHi (q := (b : ℚ)) (by exact_mod_cast (by omega : 0 < b))
          push_cast at this
          exact (Real.log_le_log (by linarith) (by exact_mod_cast hib)).trans this
        have hb1' := (Rat.cast_le (K := ℝ)).mpr hb1
        push_cast at hb1'
        have : κ * Real.log i ≤ kHi * LogCert.logHi b := by
          have hkh0 : (0 : ℝ) ≤ kHi := by norm_num [kHi]
          calc κ * Real.log i ≤ kHi * Real.log i := mul_le_mul_of_nonneg_right hk2 hlogi
            _ ≤ kHi * LogCert.logHi b := mul_le_mul_of_nonneg_left hlb hkh0
        linarith
      · have hQ : Q1 i ≤ (p2.2 : ℝ) / qB := by
          rw [le_div_iff₀ hqB]
          have := Q1_mono hib
          nlinarith
        have hla : (LogCert.logLo ((a : ℚ) + 1) : ℝ) ≤ Real.log i := by
          have := LogCert.logLo_le (q := (a : ℚ) + 1) (by positivity)
          push_cast at this ⊢
          exact this.trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + 1 ≤ i)))
        have hb2' := (Rat.cast_le (K := ℝ)).mpr hb2
        push_cast at hb2'
        have : (kLo : ℝ) * LogCert.logLo ((a : ℚ) + 1) ≤ κ * Real.log i := by
          calc (kLo : ℝ) * LogCert.logLo ((a : ℚ) + 1) ≤ kLo * Real.log i :=
                mul_le_mul_of_nonneg_left hla hk0
            _ ≤ κ * Real.log i := mul_le_mul_of_nonneg_right hk1 hlogi
        linarith
    · exact hrec.1 i (by omega) hi2

/-! ### Beyond `10⁴` -/

theorem Q1_diff {T : ℕ} (hT : 1 ≤ T) {i : ℕ} (hTi : T ≤ i) :
    Q1 i - Q1 T = Q i / i - Q T / T + ∑ n ∈ Ico T i, Q n / ((n : ℝ) * (n + 1)) := by
  induction i, hTi using Nat.le_induction with
  | base => simp
  | succ i hTi ih =>
    rw [sum_Ico_succ_top hTi, Q1_succ, Q_succ]
    have hi : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    push_cast
    have e : Q1 i + (μ (i + 1) : ℝ) ^ 2 / ((i : ℝ) + 1) - Q1 T =
        (Q1 i - Q1 T) + (μ (i + 1) : ℝ) ^ 2 / ((i : ℝ) + 1) := by ring
    rw [e, ih]
    field_simp
    ring

theorem inv_sqrt_mul_succ_le {n : ℕ} (hn : 1 ≤ n) :
    1 / (Real.sqrt n * ((n : ℝ) + 1)) ≤ 2 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) := by
  set a := Real.sqrt n
  set b := Real.sqrt (n + 1 : ℕ)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = n := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = n + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  rw [← hb2, div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  -- `a b ≤ 2 (b − a) a b²`, i.e. `1 ≤ 2 (b − a) b`, i.e. `1 = (b−a)(b+a) ≤ 2(b−a) b`
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hab), mul_pos ha hb]

theorem E_tail_gen {T i : ℕ} (hT : 1 ≤ T) (hi : T ≤ i) :
    |(Q1 i - κ * Real.log i) - (Q1 T - κ * Real.log T)| ≤
      8 / Real.sqrt T + 3 / T + κ / T := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hipos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hTi : (T : ℝ) ≤ i := by exact_mod_cast hi
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
  have hsi : Real.sqrt T ≤ Real.sqrt i := Real.sqrt_le_sqrt hTi
  have hκ0 := κ_pos
  set R : ℕ → ℝ := fun n => Q n - κ * n with hR
  have hRb : ∀ n : ℕ, |R n| ≤ 2 * Real.sqrt n + 1 := fun n => abs_Q_sub_le n
  have hdiff := Q1_diff hT hi
  have hsplit : ∑ n ∈ Ico T i, Q n / ((n : ℝ) * (n + 1)) =
      ∑ n ∈ Ico T i, R n / ((n : ℝ) * (n + 1)) + κ * ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have : (0 : ℝ) < n := by exact_mod_cast (by have := (mem_Ico.1 hn).1; omega)
    simp only [hR]; field_simp; ring
  have hQi : Q i / i = κ + R i / i := by simp only [hR]; field_simp; ring
  have hQT : Q T / T = κ + R T / T := by simp only [hR]; field_simp; ring
  have hharm_hi : ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) ≤ Real.log i - Real.log T := by
    have h1 := sum_log_one_add_inv i
    have h2 := sum_log_one_add_inv T
    have h3 := sum_Ico_consecutive (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) hT hi
    have h4 : ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) ≤ ∑ n ∈ Ico T i, Real.log (1 + 1 / (n : ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hT (mem_Ico.1 hn).1
      have := two_div_le_log n hn1
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      calc 1 / ((n : ℝ) + 1) ≤ 2 / (2 * n + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        _ ≤ _ := this
    linarith
  have hharm_lo : Real.log i - Real.log T - 1 / T ≤ ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) := by
    have h1 : ∑ n ∈ Ico T i, Real.log (1 + 1 / ((n : ℝ) + 1)) =
        Real.log ((i : ℝ) + 1) - Real.log ((T : ℝ) + 1) := by
      have := sum_Ico_sub_telescope (fun n : ℕ => Real.log ((n : ℝ) + 1)) hi
      rw [← this]
      refine sum_congr rfl fun n _ => ?_
      push_cast
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have h2 : ∑ n ∈ Ico T i, Real.log (1 + 1 / ((n : ℝ) + 1)) ≤ ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) := by
      refine sum_le_sum fun n _ => ?_
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) by positivity)
      linarith
    have h3 : Real.log (i : ℝ) ≤ Real.log ((i : ℝ) + 1) := Real.log_le_log hipos (by linarith)
    have h4 : Real.log ((T : ℝ) + 1) - Real.log T ≤ 1 / T := by
      rw [← Real.log_div (by positivity) hTpos.ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((T : ℝ) + 1) / T by positivity)
      have e : ((T : ℝ) + 1) / T - 1 = 1 / T := by field_simp; ring
      linarith
    linarith
  have hRx : ∀ x : ℕ, T ≤ x → |R x / x| ≤ 2 / Real.sqrt T + 1 / T := by
    intro x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hTx : (T : ℝ) ≤ x := by exact_mod_cast hx
    have hsx : Real.sqrt T ≤ Real.sqrt x := Real.sqrt_le_sqrt hTx
    have hsx0 : 0 < Real.sqrt x := lt_of_lt_of_le hsT hsx
    have hsq : Real.sqrt (x : ℝ) * Real.sqrt x = x := Real.mul_self_sqrt (by positivity)
    rw [abs_div, abs_of_pos hxpos]
    calc |R x| / x ≤ (2 * Real.sqrt x + 1) / x := by gcongr; exact hRb x
      _ = 2 / Real.sqrt x + 1 / x := by first | (field_simp; done) | (field_simp; nlinarith [hsq])
      _ ≤ 2 / Real.sqrt T + 1 / T := by gcongr
  have hRsum : |∑ n ∈ Ico T i, R n / ((n : ℝ) * (n + 1))| ≤ 4 / Real.sqrt T + 1 / T := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ Ico T i, |R n / ((n : ℝ) * (n + 1))| ≤
        2 * (2 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ))) + (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hT (mem_Ico.1 hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * (n + 1))]
      have h1 := hRb n
      have h2 := inv_sqrt_mul_succ_le hn1
      have e1 : (2 * Real.sqrt n + 1) / ((n : ℝ) * (n + 1)) =
          2 * (1 / (Real.sqrt n * ((n : ℝ) + 1))) + (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
        push_cast
        field_simp
        nlinarith [hsq]
      calc |R n| / ((n : ℝ) * (n + 1)) ≤ (2 * Real.sqrt n + 1) / ((n : ℝ) * (n + 1)) := by
            gcongr
        _ = _ := e1
        _ ≤ _ := by linarith
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have t1 := sum_Ico_sub_telescope (fun n : ℕ => -(1 / Real.sqrt n)) hi
    have t2 := sum_Ico_sub_telescope (fun n : ℕ => -(1 / (n : ℝ))) hi
    rw [show ∑ n ∈ Ico T i, (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) =
      ∑ n ∈ Ico T i, (-(1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) - -(1 / Real.sqrt (n : ℝ))) from
      sum_congr rfl fun _ _ => by ring, t1]
    rw [show ∑ n ∈ Ico T i, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
      ∑ n ∈ Ico T i, (-(1 / ((n + 1 : ℕ) : ℝ)) - -(1 / (n : ℝ))) from
      sum_congr rfl fun _ _ => by ring, t2]
    have : 0 ≤ 1 / Real.sqrt i := by positivity
    have : 0 ≤ 1 / (i : ℝ) := by positivity
    have : 4 / Real.sqrt T = 4 * (1 / Real.sqrt T) := by ring
    linarith
  have hmain : (Q1 i - κ * Real.log i) - (Q1 T - κ * Real.log T) =
      R i / i - R T / T + ∑ n ∈ Ico T i, R n / ((n : ℝ) * (n + 1)) +
        κ * (∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) - (Real.log i - Real.log T)) := by
    rw [hsplit, hQi, hQT] at hdiff
    linarith
  rw [hmain]
  have hk : |κ * (∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) - (Real.log i - Real.log T))| ≤ κ * (1 / T) := by
    rw [abs_mul, abs_of_pos hκ0]
    gcongr
    rw [abs_le]; constructor <;> linarith
  have h3 := abs_add_three (R i / i - R T / T) (∑ n ∈ Ico T i, R n / ((n : ℝ) * (n + 1)))
    (κ * (∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) - (Real.log i - Real.log T)))
  have hsub := abs_sub (R i / i) (R T / T)
  have hRi := hRx i hi
  have hRT := hRx T le_rfl
  have : κ * (1 / (T : ℝ)) = κ / T := by ring
  have e8 : 8 / Real.sqrt T = 2 / Real.sqrt T + 2 / Real.sqrt T + 4 / Real.sqrt T := by ring
  have e3 : 3 / (T : ℝ) = 1 / T + 1 / T + 1 / T := by ring
  linarith

theorem E_tail {i : ℕ} (hi : 10 ^ 4 ≤ i) :
    |(Q1 i - κ * Real.log i) - (Q1 (10 ^ 4) - κ * Real.log (10 ^ 4 : ℕ))| ≤ 804 / 10 ^ 4 := by
  have h := E_tail_gen (T := 10 ^ 4) (by norm_num) hi
  have hs : Real.sqrt ((10 ^ 4 : ℕ) : ℝ) = 100 := by
    rw [show ((10 ^ 4 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at h
  have := κ_hi
  refine h.trans ?_
  push_cast
  nlinarith

/-- The constants of Lemma 5(c). -/
noncomputable def eLo : ℝ := 0.96
noncomputable def eHi : ℝ := 1.17

/-- **Lemma 5(c)** at integers: `κ log i + 0.96 ≤ Q₁(i) ≤ κ log i + 1.17` for `i ≥ 1`. -/
theorem Q1_bounds {i : ℕ} (hi : 1 ≤ i) :
    κ * Real.log i + eLo ≤ Q1 i ∧ Q1 i ≤ κ * Real.log i + eHi := by
  have hc := checkBlocks_sound qblocks 0 0 0 qcheck (by simp [Q1]) (by simp [Q1])
  by_cases hiT : i ≤ 10 ^ 4
  · obtain ⟨h1, h2⟩ := hc.1 i (by omega) hiT
    have e1 : (eLoQ : ℝ) = eLo := by norm_num [eLoQ, eLo]
    have e2 : (eHiQ : ℝ) = eHi := by norm_num [eHiQ, eHi]
    rw [e1] at h1; rw [e2] at h2
    constructor <;> linarith
  · have ht := E_tail (i := i) (by omega)
    obtain ⟨h3, h4⟩ := hc.2
    have e3 : (ETlo : ℝ) = 10441 / 10 ^ 4 := by norm_num [ETlo]
    have e4 : (EThi : ℝ) = 10443 / 10 ^ 4 := by norm_num [EThi]
    rw [e3] at h3; rw [e4] at h4
    rw [abs_le] at ht
    constructor
    · simp only [eLo]; linarith [ht.1]
    · simp only [eHi]; linarith [ht.2]

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.SquarefreeData

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Proposition 8, step 1: the `j`-sum

`|∑_{j ≤ D/y} μ(j) ρ(D/j)| ≤ D · J`, where, with `V = 10¹⁰`,
`J = [D₊ > V] C₅ J_sq + 1.6κ/√y + 0.8(4 − κ + log(D₊/y))/√D₋ + κ/y + 2/√(D₋ y) + 1/D₋` and
`J_sq = κ (log(L₊/log V) + 2/log² V) + 0.21/log V + 0.96/L₋` (Lemma 5(b), (c), (d) in their
discrete forms, and Lemma 5(a)).
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius

/-- `V = 10¹⁰`. -/
def Vn : ℕ := 10 ^ 10

/-- `C₅` as a rational. -/
def C5q : ℚ := 77629 / 10 ^ 7

/-- A lower bound for `log V`. -/
def logVLo : ℚ := LogCert.logLo (10 ^ 10)

theorem logVLo_le : (logVLo : ℝ) ≤ Real.log Vn := by
  have := LogCert.logLo_le (q := (10 ^ 10 : ℚ)) (by norm_num)
  rw [show ((Vn : ℕ) : ℝ) = ((10 ^ 10 : ℚ) : ℝ) by norm_num [Vn]]
  exact this

theorem logVLo_pos : (23 : ℚ) ≤ logVLo := by unfold logVLo; decide +kernel

/-- The bound for `∑_{j ≤ D/V} μ²(j)/(j log(D/j))`. -/
def jsqW (Lm Lp : ℚ) : ℚ :=
  kHi * (LogCert.logHi (Lp / logVLo) + 2 / logVLo ^ 2) + (eHiQ - eLoQ) / logVLo + eLoQ / Lm

/-- The bound for the `j`-sum, divided by `D`. -/
def jW (Dlo Dhi y : ℕ) (sD sy Lm Lp : ℚ) : ℚ :=
  (if Vn < Dhi then C5q * jsqW Lm Lp else 0) + 8 / 5 * kHi / sy +
    4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD + kHi / y + 2 / (sD * sy) + 1 / Dlo

theorem abs_moebius_eq_sq (j : ℕ) : |(μ j : ℝ)| = (μ j : ℝ) ^ 2 := by
  rcases moebius_eq_or j with h | h | h <;> simp [h]

theorem C5_eq : C5 = (C5q : ℝ) := by unfold C5 C5q; norm_num

theorem logVLo_ge23 : (23 : ℝ) ≤ logVLo := by
  have h23 := logVLo_pos
  have : ((23 : ℚ) : ℝ) ≤ logVLo := by exact_mod_cast h23
  have e : ((23 : ℚ) : ℝ) = 23 := by norm_num
  linarith

attribute [local irreducible] LogCert.logHi LogCert.logLo in
theorem jsqW_nonneg {Lm Lp : ℚ} (hLm0 : 0 < Lm) (hLpV : (logVLo : ℝ) ≤ Lp) :
    (0 : ℝ) ≤ jsqW Lm Lp := by
  have hV0 : (0 : ℝ) < logVLo := lt_of_lt_of_le (by norm_num) logVLo_ge23
  have hq : (0 : ℚ) < Lp / logVLo := by
    have h1 : (0 : ℚ) < logVLo := lt_of_lt_of_le (by norm_num) logVLo_pos
    have h2 : (0 : ℝ) < Lp := lt_of_lt_of_le hV0 hLpV
    have h3 : (0 : ℚ) < Lp := by exact_mod_cast h2
    positivity
  have h1 := LogCert.le_logHi hq
  have h2 : 0 ≤ Real.log (((Lp / logVLo : ℚ) : ℝ)) := by
    apply Real.log_nonneg; push_cast; rw [le_div_iff₀ hV0]; linarith
  have h3 : (0 : ℝ) ≤ ((LogCert.logHi (Lp / logVLo) : ℚ) : ℝ) := le_trans h2 h1
  unfold jsqW; push_cast
  have : (0 : ℝ) ≤ (kHi : ℝ) := by norm_num [kHi]
  have : (0 : ℝ) ≤ ((eHiQ : ℚ) : ℝ) - eLoQ := by norm_num [eHiQ, eLoQ]
  have hLm0' : (0 : ℝ) < Lm := by exact_mod_cast hLm0
  have : (0 : ℝ) ≤ (eLoQ : ℝ) / Lm := div_nonneg (by norm_num [eLoQ]) hLm0'.le
  positivity

attribute [local irreducible] LogCert.logHi LogCert.logLo in
theorem jsq_part {D J1 : ℕ} {Lm Lp : ℚ} (hJ1pos : 1 ≤ J1) (hJ1D : (J1 : ℝ) < D)
    (hJ1r : (J1 : ℝ) ≤ D / Vn) (hLm0 : 0 < Lm) (hLmL : (Lm : ℝ) ≤ Real.log D)
    (hLLp : Real.log D ≤ Lp) :
    ∑ j ∈ Icc 1 J1, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) ≤ (jsqW Lm Lp : ℝ) := by
  have hκ := κ_mem
  have hDpos : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ J1 := by exact_mod_cast hJ1pos
    linarith
  have h5d := sum_sq_div_log_le (J := J1) (D := D) (eLo := eLo) (eHi := eHi) hJ1pos hJ1D
    (fun i hi1 _ => Q1_bounds hi1)
  refine h5d.trans ?_
  set L := Real.log D
  set ℓ := Real.log (J1 : ℝ)
  have hJ1pos_r : (0 : ℝ) < J1 := by exact_mod_cast hJ1pos
  have hW : Real.log Vn ≤ L - ℓ := by
    have : ℓ ≤ Real.log ((D : ℝ) / Vn) := Real.log_le_log hJ1pos_r hJ1r
    rw [Real.log_div hDpos.ne' (by unfold Vn; norm_num)] at this
    linarith
  have hV0 := logVLo_ge23
  have hV0' : (0 : ℝ) < logVLo := lt_of_lt_of_le (by norm_num) hV0
  have hWlo : (logVLo : ℝ) ≤ L - ℓ := logVLo_le.trans hW
  have hWpos : 0 < L - ℓ := lt_of_lt_of_le hV0' hWlo
  have hLm0' : (0 : ℝ) < Lm := by exact_mod_cast hLm0
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by exact_mod_cast hJ1pos)
  have hL0 : 0 < L := lt_of_lt_of_le hLm0' hLmL
  have hratio : L / (L - ℓ) ≤ Lp / logVLo := by
    rw [div_le_div_iff₀ hWpos hV0']
    exact mul_le_mul hLLp hWlo hV0'.le (le_trans hL0.le hLLp)
  have hq : (0 : ℚ) < Lp / logVLo := by
    have h1 : (0 : ℚ) < logVLo := lt_of_lt_of_le (by norm_num) logVLo_pos
    have h2 : (0 : ℝ) < Lp := lt_of_lt_of_le hL0 hLLp
    have h3 : (0 : ℚ) < Lp := by exact_mod_cast h2
    positivity
  have hlog1 : Real.log (L / (L - ℓ)) ≤ LogCert.logHi (Lp / logVLo) := by
    have h1 := LogCert.le_logHi hq
    push_cast at h1
    exact (Real.log_le_log (div_pos hL0 hWpos) hratio).trans h1
  have hlog0 : 0 ≤ Real.log (L / (L - ℓ)) := Real.log_nonneg (by
    rw [le_div_iff₀ hWpos]; linarith)
  have hsq : 2 / (L - ℓ) ^ 2 ≤ 2 / (logVLo : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hV0'.le hWlo 2)
  have he1 : (eHi - eLo) / (L - ℓ) ≤ ((eHiQ : ℝ) - eLoQ) / logVLo := by
    have : eHi - eLo = ((eHiQ : ℝ) - eLoQ) := by norm_num [eHi, eLo, eHiQ, eLoQ]
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num [eHiQ, eLoQ]) hV0' hWlo
  have he2 : eLo / L ≤ (eLoQ : ℝ) / Lm := by
    have : eLo = (eLoQ : ℝ) := by norm_num [eLo, eLoQ]
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num [eLoQ]) hLm0' hLmL
  have hκk : κ * (Real.log (L / (L - ℓ)) + 2 / (L - ℓ) ^ 2) ≤
      (kHi : ℝ) * (LogCert.logHi (Lp / logVLo) + 2 / (logVLo : ℝ) ^ 2) := by
    apply mul_le_mul hκ.2 (add_le_add hlog1 hsq) (by positivity) (by norm_num [kHi])
  unfold jsqW; push_cast
  linarith

attribute [local irreducible] LogCert.logHi LogCert.logLo LogCert.sqrtLo in
theorem jsum_bound (h : Inputs) {Dlo Dhi D y : ℕ} {sD sy Lm Lp : ℚ}
    (hX0 : X0 ≤ Dlo) (hy1 : 1500 ≤ y) (hy2 : y ≤ 2 ^ 20) (hy33 : 33 * y ≤ Dlo)
    (hD1 : Dlo ≤ D) (hD2 : D < Dhi)
    (hsD0 : 0 < sD) (hsD : (sD : ℝ) ≤ Real.sqrt Dlo) (hsy0 : 0 < sy) (hsy : (sy : ℝ) ≤ Real.sqrt y)
    (hLm0 : 0 < Lm) (hLm : (Lm : ℝ) ≤ Real.log Dlo) (hLp : Real.log Dhi ≤ Lp) :
    |∑ j ∈ Icc 1 (D / y), (μ j : ℝ) * ρ (D / j)| ≤ D * (jW Dlo Dhi y sD sy Lm Lp : ℝ) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < D)
  have hDlopos : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
  have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hsy' : 0 < Real.sqrt y := Real.sqrt_pos.2 hypos
  have hsD' : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  have hsDD : Real.sqrt Dlo ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD1)
  have hsqD : Real.sqrt (D : ℝ) * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
  have hsqy : Real.sqrt (y : ℝ) * Real.sqrt y = y := Real.mul_self_sqrt hypos.le
  have hsD0' : (0 : ℝ) < sD := by exact_mod_cast hsD0
  have hsy0' : (0 : ℝ) < sy := by exact_mod_cast hsy0
  have hκ := κ_mem
  have hκ0 := κ_pos
  have hJ12' : D / Vn ≤ D / y := Nat.div_le_div_left (by unfold Vn; omega) (by omega)
  have hJ2pos' : 1 ≤ D / y := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  set J1 := D / Vn with hJ1
  set J2 := D / y with hJ2
  have hJ12 : J1 ≤ J2 := hJ12'
  have hJ2pos : 1 ≤ J2 := hJ2pos'
  clear_value J1 J2
  have hJ2real : (J2 : ℝ) ≤ D / y := by rw [hJ2]; exact Nat.cast_div_le
  -- termwise bounds
  have hS : ∀ j ∈ Icc 1 J1, |(μ j : ℝ) * ρ (D / j)| ≤
      C5 * D * ((μ j : ℝ) ^ 2 / (j * Real.log (D / j))) + (μ j : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hv : (Vn : ℝ) ≤ (D : ℝ) / j := by
      rw [le_div_iff₀ hjpos]
      exact_mod_cast (by have := (Nat.le_div_iff_mul_le (by unfold Vn; omega)).1 (hJ1 ▸ hj2); linarith [mul_comm j Vn])
    have hv22 : Real.exp 22 ≤ (D : ℝ) / j := le_trans exp22_le (by unfold Vn at hv; exact_mod_cast hv)
    have hfl : D / j = ⌊(D : ℝ) / j⌋₊ := (Nat.floor_div_eq_div (K := ℝ) D j).symm
    have hρ := rho_S h hv22
    rw [← hfl] at hρ
    have hlog : 0 < Real.log ((D : ℝ) / j) := Real.log_pos (by
      have : (1 : ℝ) < Vn := by unfold Vn; norm_num
      linarith)
    rw [abs_mul, abs_moebius_eq_sq]
    have hμ0 : 0 ≤ (μ j : ℝ) ^ 2 := sq_nonneg _
    calc (μ j : ℝ) ^ 2 * |ρ (D / j)| ≤ (μ j : ℝ) ^ 2 * (C5 * (D / j) / Real.log (D / j) + 1) :=
          mul_le_mul_of_nonneg_left hρ hμ0
      _ = C5 * D * ((μ j : ℝ) ^ 2 / (j * Real.log (D / j))) + (μ j : ℝ) ^ 2 := by
          field_simp
  have hP : ∀ j ∈ Ioc J1 J2, |(μ j : ℝ) * ρ (D / j)| ≤
      4 / 5 * Real.sqrt D * ((μ j : ℝ) ^ 2 / Real.sqrt j) + (μ j : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Ioc.1 hj
    have hjpos' : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le _) hj1
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hjpos'
    have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 hjpos
    have hvy : (1500 : ℝ) ≤ (D : ℝ) / j := by
      rw [le_div_iff₀ hjpos]
      have := (Nat.le_div_iff_mul_le (by omega)).1 (hJ2 ▸ hj2)
      have : (y : ℝ) * j ≤ D := by exact_mod_cast (by linarith [mul_comm j y])
      have : (1500 : ℝ) ≤ y := by exact_mod_cast hy1
      nlinarith
    have hvV : (D : ℝ) / j ≤ 10 ^ 10 := by
      rw [div_le_iff₀ hjpos]
      have h1 : D < (J1 + 1) * Vn := by
        rw [hJ1]
        have h3 := Nat.div_add_mod D Vn
        have h4 := Nat.mod_lt D (show Vn > 0 by unfold Vn; norm_num)
        nlinarith
      have h2 : (J1 + 1) * Vn ≤ j * Vn := Nat.mul_le_mul_right _ hj1
      have : D ≤ j * Vn := by omega
      have : (D : ℝ) ≤ j * Vn := by exact_mod_cast this
      unfold Vn at this; push_cast at this; linarith
    have hfl : D / j = ⌊(D : ℝ) / j⌋₊ := (Nat.floor_div_eq_div (K := ℝ) D j).symm
    have hρ := rho_P h hvy hvV
    rw [← hfl] at hρ
    rw [abs_mul, abs_moebius_eq_sq]
    have hμ0 : 0 ≤ (μ j : ℝ) ^ 2 := sq_nonneg _
    have hsq : Real.sqrt ((D : ℝ) / j) = Real.sqrt D / Real.sqrt j := Real.sqrt_div' _ hjpos.le
    calc (μ j : ℝ) ^ 2 * |ρ (D / j)| ≤ (μ j : ℝ) ^ 2 * (0.8 * Real.sqrt ((D : ℝ) / j) + 1) :=
          mul_le_mul_of_nonneg_left hρ hμ0
      _ = 4 / 5 * Real.sqrt D * ((μ j : ℝ) ^ 2 / Real.sqrt j) + (μ j : ℝ) ^ 2 := by
          rw [hsq]; field_simp; ring
  -- assemble the three parts
  set A := ∑ j ∈ Icc 1 J1, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) with hA
  set B := ∑ j ∈ Icc 1 J2, (μ j : ℝ) ^ 2 / Real.sqrt j with hB
  have hsplit : Icc 1 J2 = Icc 1 J1 ∪ Ioc J1 J2 := by
    ext j; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 J1) (Ioc J1 J2) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hQsplit : Q J2 = ∑ j ∈ Icc 1 J1, (μ j : ℝ) ^ 2 + ∑ j ∈ Ioc J1 J2, (μ j : ℝ) ^ 2 := by
    rw [Q, hsplit, sum_union hdisj]
  have hBsub : ∑ j ∈ Ioc J1 J2, (μ j : ℝ) ^ 2 / Real.sqrt j ≤ B := by
    rw [hB, hsplit, sum_union hdisj]
    have : 0 ≤ ∑ j ∈ Icc 1 J1, (μ j : ℝ) ^ 2 / Real.sqrt j := sum_nonneg fun _ _ => by positivity
    linarith
  have hmain : |∑ j ∈ Icc 1 J2, (μ j : ℝ) * ρ (D / j)| ≤ C5 * D * A + 4 / 5 * Real.sqrt D * B + Q J2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hsplit, sum_union hdisj]
    have h1 := sum_le_sum hS
    have h2 := sum_le_sum hP
    rw [sum_add_distrib, ← mul_sum] at h1
    rw [sum_add_distrib, ← mul_sum] at h2
    have h3 : 4 / 5 * Real.sqrt D * ∑ j ∈ Ioc J1 J2, (μ j : ℝ) ^ 2 / Real.sqrt j ≤ 4 / 5 * Real.sqrt D * B :=
      mul_le_mul_of_nonneg_left hBsub (by positivity)
    rw [hQsplit]
    linarith
  refine hmain.trans ?_
  -- the parts
  have hB' := sum_sq_div_sqrt_le J2
  have hQ' := Q_le J2
  have hsJ2 : Real.sqrt (J2 : ℝ) ≤ Real.sqrt D / Real.sqrt y := by
    rw [← Real.sqrt_div' _ hypos.le]; exact Real.sqrt_le_sqrt hJ2real
  have hJ2pos_r : (1 : ℝ) ≤ J2 := by exact_mod_cast hJ2pos
  have hlogJ2 : Real.log J2 ≤ LogCert.logHi ((Dhi : ℚ) / y) := by
    have h1 : Real.log (J2 : ℝ) ≤ Real.log ((Dhi : ℝ) / y) := by
      apply Real.log_le_log (by linarith)
      refine hJ2real.trans ?_
      gcongr
    have h2 := LogCert.le_logHi (q := (Dhi : ℚ) / y) (by
      have : (0 : ℚ) < Dhi := by exact_mod_cast (by omega : 0 < Dhi)
      have : (0 : ℚ) < y := by exact_mod_cast (by omega : 0 < y)
      positivity)
    push_cast at h2
    linarith
  have hlogJ2' : 0 ≤ Real.log (J2 : ℝ) := Real.log_nonneg hJ2pos_r
  have hsDsD : Real.sqrt D * sD ≤ D := by
    calc Real.sqrt D * sD ≤ Real.sqrt D * Real.sqrt D :=
          mul_le_mul_of_nonneg_left (hsD.trans hsDD) (Real.sqrt_nonneg _)
      _ = D := hsqD
  have hsqrtD_le : Real.sqrt D ≤ D / sD := by rw [le_div_iff₀ hsD0']; exact hsDsD
  have hBpart : 4 / 5 * Real.sqrt D * B ≤
      D * (8 / 5 * (kHi : ℝ) / sy + 4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD) := by
    have e1 : κ * (2 * Real.sqrt J2 - 1) + 4 + Real.log J2 ≤
        2 * κ * (Real.sqrt D / Real.sqrt y) + (4 - κ + Real.log J2) := by nlinarith
    have hB2 := hB'.trans e1
    have hpos1 : 0 ≤ 4 - κ + Real.log J2 := by linarith [κ_hi]
    have t1 : 4 / 5 * Real.sqrt D * (2 * κ * (Real.sqrt D / Real.sqrt y)) ≤ D * (8 / 5 * (kHi : ℝ) / sy) := by
      have : 4 / 5 * Real.sqrt D * (2 * κ * (Real.sqrt D / Real.sqrt y)) = D * (8 / 5 * κ / Real.sqrt y) := by
        have e : 4 / 5 * Real.sqrt D * (2 * κ * (Real.sqrt D / Real.sqrt y)) =
            8 / 5 * κ * (Real.sqrt D * Real.sqrt D) / Real.sqrt y := by ring
        rw [e, hsqD]; ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hDpos.le
      apply div_le_div₀ (by norm_num [kHi]) (by linarith [hκ.2]) hsy0' hsy
    have t2 : 4 / 5 * Real.sqrt D * (4 - κ + Real.log J2) ≤
        D * (4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD) := by
      have hk : 4 - κ + Real.log J2 ≤ 4 - kLo + LogCert.logHi ((Dhi : ℚ) / y) := by linarith [hκ.1]
      calc 4 / 5 * Real.sqrt D * (4 - κ + Real.log J2)
          ≤ 4 / 5 * (D / sD) * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) := by
            have h4 : 4 / 5 * Real.sqrt D ≤ 4 / 5 * (D / sD) := by linarith
            have h5 : (0 : ℝ) ≤ 4 / 5 * (D / sD) := by positivity
            exact mul_le_mul h4 hk hpos1 h5
        _ = D * (4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD) := by ring
    calc 4 / 5 * Real.sqrt D * B ≤ 4 / 5 * Real.sqrt D * (2 * κ * (Real.sqrt D / Real.sqrt y) + (4 - κ + Real.log J2)) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ ≤ _ := by rw [mul_add, mul_add]; linarith [t1, t2]
  have hQpart : Q J2 ≤ D * ((kHi : ℝ) / y + 2 / (sD * sy) + 1 / Dlo) := by
    have t1 : κ * J2 ≤ D * ((kHi : ℝ) / y) := by
      calc κ * J2 ≤ kHi * (D / y) := mul_le_mul hκ.2 hJ2real (by positivity) (by
            have : (0 : ℝ) ≤ kHi := by norm_num [kHi]
            exact this)
        _ = D * ((kHi : ℝ) / y) := by ring
    have t2 : 2 * Real.sqrt J2 ≤ D * (2 / (sD * sy)) := by
      calc 2 * Real.sqrt J2 ≤ 2 * (Real.sqrt D / sy) := by
            gcongr; exact hsJ2.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsy0' hsy)
        _ ≤ 2 * ((D / sD) / sy) := by gcongr
        _ = D * (2 / (sD * sy)) := by field_simp
    have t3 : (1 : ℝ) ≤ D * (1 / Dlo) := by
      rw [mul_one_div, le_div_iff₀ hDlopos, one_mul]; exact_mod_cast hD1
    linarith
  have hApart : C5 * D * A ≤ D * ((if Vn < Dhi then C5q * jsqW Lm Lp else 0 : ℚ) : ℝ) := by
    have hC50 : (0 : ℝ) ≤ C5 := by unfold C5; norm_num
    by_cases hJ10 : J1 = 0
    · have hA0 : A = 0 := by rw [hA, hJ10]; simp
      rw [hA0, mul_zero]
      split_ifs with hV
      · have hLpV : (logVLo : ℝ) ≤ Lp := by
          have h1 := logVLo_le
          have h2 : Real.log Vn ≤ Real.log Dhi :=
            Real.log_le_log (by unfold Vn; norm_num) (by exact_mod_cast hV.le)
          exact h1.trans (h2.trans hLp)
        have hj := jsqW_nonneg hLm0 hLpV
        have : (0 : ℝ) ≤ C5q := by norm_num [C5q]
        push_cast
        exact mul_nonneg hDpos.le (mul_nonneg this hj)
      · simp
    · have hJ1pos : 1 ≤ J1 := Nat.one_le_iff_ne_zero.2 hJ10
      have hDV : Vn ≤ D := by
        have := (Nat.le_div_iff_mul_le (by unfold Vn; norm_num)).1 (hJ1 ▸ hJ1pos); omega
      have hV : Vn < Dhi := lt_of_le_of_lt hDV hD2
      rw [if_pos hV]
      have hJ1D : (J1 : ℝ) < D := by
        have : J1 < D := hJ1 ▸ Nat.div_lt_self (by unfold X0 at hX0; omega) (by unfold Vn; norm_num)
        exact_mod_cast this
      have hJ1r : (J1 : ℝ) ≤ D / Vn := by rw [hJ1]; exact Nat.cast_div_le
      have hLmL : (Lm : ℝ) ≤ Real.log D := hLm.trans (Real.log_le_log hDlopos (by exact_mod_cast hD1))
      have hLLp : Real.log D ≤ Lp := (Real.log_le_log hDpos (by exact_mod_cast hD2.le)).trans hLp
      have hAle := jsq_part hJ1pos hJ1D hJ1r hLm0 hLmL hLLp
      rw [← hA] at hAle
      push_cast
      rw [← C5_eq]
      calc C5 * D * A ≤ C5 * D * (jsqW Lm Lp : ℝ) := mul_le_mul_of_nonneg_left hAle (by positivity)
        _ = D * (C5 * (jsqW Lm Lp : ℝ)) := by ring
  unfold jW
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_add]
  have e1 : (((8 / 5 * kHi / sy : ℚ)) : ℝ) = 8 / 5 * (kHi : ℝ) / sy := by push_cast; ring
  have e2 : (((4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD : ℚ)) : ℝ) =
      4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD := by push_cast; ring
  have e3 : (((kHi / y : ℚ)) : ℝ) = (kHi : ℝ) / y := by push_cast; ring
  have e4 : (((2 / (sD * sy) : ℚ)) : ℝ) = 2 / (sD * sy) := by push_cast; ring
  have e5 : (((1 / Dlo : ℚ)) : ℝ) = 1 / Dlo := by push_cast; ring
  rw [e1, e2, e3, e4, e5]
  have := hBpart
  have := hQpart
  have := hApart
  rw [mul_add, mul_add, mul_add, mul_add, mul_add]
  rw [mul_add] at hBpart
  rw [mul_add, mul_add] at hQpart
  linarith

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.JSum

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Proposition 8 (steps 2–3) and Corollary 9 of the note, abstractly

`step_abstract` takes Step 1 of Proposition 8 as the hypothesis
`|N(D)| ≤ |M(D)| + D·X` on the cell `[D_-, D_+)` and proves `(H_i)`. Step 2 of the note ("the first
failure") becomes strong induction on the integers of the cell, which is possible because `N` and
`M` are step functions.

`cell_m_bound` is Corollary 9.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open Finset Real

/-- **Proposition 8**, steps 2 and 3. -/
theorem step_abstract (h : Inputs) {Dlo Dhi : ℕ} {ν η X I Lm : ℝ}
    (hX0 : X0 ≤ Dlo) (hlt : Dlo < Dhi)
    (hLm1 : 1 < Lm) (hLmle : Lm ≤ Real.log Dlo)
    (hI : Iint X0 Dlo ≤ I)
    (hNM : ∀ D : ℕ, Dlo ≤ D → D < Dhi → |N D| ≤ |M D| + D * X)
    (hν0 : 0 ≤ ν)
    (hν : X + (C0B + I) / Dlo ≤ ν * (1 - 1 / Lm - (1 - (Dlo : ℝ) / Dhi) / Lm ^ 2))
    (hη : ν / Lm + (C0B + I) / Dlo + ν * (1 - (Dlo : ℝ) / Dhi) / Lm ^ 2 ≤ η) :
    ∀ n : ℕ, Dlo ≤ n → n < Dhi → |N n| ≤ ν * n ∧ |M n| ≤ η * n := by
  have hC0 := abs_C0_le_C0B h
  have hDlo : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
  have hDhi : (0 : ℝ) < Dhi := by exact_mod_cast (by omega : 0 < Dhi)
  have hLm0 : 0 < Lm := by linarith
  have hI0 : 0 ≤ Iint X0 Dlo := sum_nonneg fun n hn => mul_nonneg (abs_nonneg _)
    (inv_log_sub_nonneg (by have := (mem_Ico.1 hn).1; unfold X0 at this; omega))
  have hC0B : 0 ≤ C0B := by unfold C0B; norm_num
  set δ : ℝ := 1 - (Dlo : ℝ) / Dhi with hδ
  -- `|M(D)| ≤ C₀ + |N(D)|/L_- + I + ν (D − D_-)/L_-²`, given `|N| ≤ ν` on `[D_-, D)`
  have hMb : ∀ D : ℕ, Dlo ≤ D → D < Dhi → (∀ u, Dlo ≤ u → u < D → |N u| ≤ ν * u) →
      |M D| ≤ C0B + |N D| / Lm + I + ν * ((D : ℝ) - Dlo) / Lm ^ 2 := by
    intro D h1 h2 hN
    have hD : (0 : ℝ) < D := by linarith [(by exact_mod_cast h1 : (Dlo : ℝ) ≤ D)]
    have h3 := abs_M_le_of_N (x := D) (le_trans hX0 h1)
    rw [Iint_add hX0 h1] at h3
    have h4 := Iint_le (a := Dlo) (b := D) (by unfold X0 at hX0; omega) h1 hν0 hLm0 hLmle hN
    have h5 : |N D| / Real.log D ≤ |N D| / Lm := by
      apply div_le_div_of_nonneg_left (abs_nonneg _) hLm0
      exact hLmle.trans (Real.log_le_log hDlo (by exact_mod_cast h1))
    linarith
  -- `D − D_- ≤ δ D`
  have hδD : ∀ D : ℕ, D < Dhi → ((D : ℝ) - Dlo) ≤ δ * D := by
    intro D hD
    have : (D : ℝ) ≤ Dhi := by exact_mod_cast hD.le
    rw [hδ, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_sub_iff_left, div_le_iff₀ hDhi]
    exact mul_le_mul_of_nonneg_left this hDlo.le
  have hδ0 : 0 ≤ δ := by
    rw [hδ, sub_nonneg, div_le_one hDhi]; exact_mod_cast hlt.le
  -- Step 2: strong induction on the integers of the cell
  have hN : ∀ n : ℕ, Dlo ≤ n → n < Dhi → |N n| ≤ ν * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h1 h2
      have hn : (Dlo : ℝ) ≤ n := by exact_mod_cast h1
      have hnpos : (0 : ℝ) < n := by linarith
      have hprev : ∀ u, Dlo ≤ u → u < n → |N u| ≤ ν * u := fun u hu1 hu2 =>
        ih u hu2 hu1 (lt_trans hu2 h2)
      have hM := hMb n h1 h2 hprev
      have hNM' := hNM n h1 h2
      have hd := hδD n h2
      -- `|N|(1 − 1/L) ≤ C₀ + I + ν δ n/L² + n X ≤ n ((C₀+I)/D_- + νδ/L² + X)`
      have hCI : C0B + I ≤ (C0B + I) / Dlo * n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hDlo]
        exact mul_le_mul_of_nonneg_left hn (by linarith)
      have key : |N n| * (1 - 1 / Lm) ≤ n * (X + (C0B + I) / Dlo + ν * δ / Lm ^ 2) := by
        have e1 : |N n| * (1 - 1 / Lm) = |N n| - |N n| / Lm := by ring
        have e2 : ν * ((n : ℝ) - Dlo) / Lm ^ 2 ≤ ν * δ / Lm ^ 2 * n := by
          rw [div_mul_eq_mul_div, mul_assoc]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hd hν0
        nlinarith
      have hfac : 0 < 1 - 1 / Lm := by
        rw [sub_pos, div_lt_one hLm0]; exact hLm1
      have h3 : n * (X + (C0B + I) / Dlo + ν * δ / Lm ^ 2) ≤ ν * n * (1 - 1 / Lm) := by
        have : X + (C0B + I) / Dlo + ν * δ / Lm ^ 2 ≤ ν * (1 - 1 / Lm) := by
          have e : ν * (1 - 1 / Lm - δ / Lm ^ 2) = ν * (1 - 1 / Lm) - ν * δ / Lm ^ 2 := by ring
          linarith
        nlinarith
      have := le_trans key h3
      exact le_of_mul_le_mul_right this hfac
  intro n h1 h2
  refine ⟨hN n h1 h2, ?_⟩
  -- Step 3
  have hn : (Dlo : ℝ) ≤ n := by exact_mod_cast h1
  have hnpos : (0 : ℝ) < n := by linarith
  have hM := hMb n h1 h2 (fun u hu1 hu2 => hN u hu1 (lt_trans hu2 h2))
  have hNn := hN n h1 h2
  have hd := hδD n h2
  have hCI : C0B + I ≤ (C0B + I) / Dlo * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hDlo]
    exact mul_le_mul_of_nonneg_left hn (by linarith)
  have e1 : |N n| / Lm ≤ ν / Lm * n := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hNn hLm0.le
  have e2 : ν * ((n : ℝ) - Dlo) / Lm ^ 2 ≤ ν * δ / Lm ^ 2 * n := by
    rw [div_mul_eq_mul_div, mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hd hν0
  nlinarith

/-- **Corollary 9**. -/
theorem cell_m_bound (h : Inputs) {Dlo Dhi : ℕ} {η T Lp : ℝ}
    (hX0 : X0 ≤ Dlo) (hlt : Dlo < Dhi)
    (hM : ∀ n : ℕ, Dlo ≤ n → n < Dhi → |M n| ≤ η * n)
    (hT : ∑ t ∈ Ico X0 Dlo, |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ T)
    (hLp : Real.log Dhi ≤ Lp) :
    ∀ n : ℕ, Dlo ≤ n → n < Dhi → |msum n| * Real.log (n + 1) ≤
      Lp * (η + max ((I0B + T) / Dlo) ((I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi) + Lp / Dlo) := by
  intro n h1 h2
  have hDlo : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
  have hn : (Dlo : ℝ) ≤ n := by exact_mod_cast h1
  have hnpos : (0 : ℝ) < n := by linarith
  have hnDhi : (n : ℝ) + 1 ≤ Dhi := by exact_mod_cast h2
  have hEM := el_marraki (x := n) (by unfold X0 at hX0; omega)
  have hS0 := S_X0_le h
  -- `S(n) ≤ I₀ + T + η (n − D_-)`
  have hSn : S n ≤ I0B + T + η * ((n : ℝ) - Dlo) := by
    have e : S n = S X0 + ∑ t ∈ Ico X0 Dlo, |M t| * Real.log (1 + 1 / (t : ℝ)) +
        ∑ t ∈ Ico Dlo n, |M t| * Real.log (1 + 1 / (t : ℝ)) := by
      unfold S
      rw [sum_Ico_consecutive _ (by unfold X0; omega) hX0, sum_Ico_consecutive _ (by unfold X0 at hX0; omega) h1]
    have h3 : ∑ t ∈ Ico Dlo n, |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ η * ((n : ℝ) - Dlo) := by
      have hcard : ((n : ℝ) - Dlo) = ∑ t ∈ Ico Dlo n, (1 : ℝ) := by simp [Nat.cast_sub h1]
      rw [hcard, mul_sum]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ht1, ht2⟩ := mem_Ico.1 ht
      have htpos : (0 : ℝ) < t := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < t)
      have hMt := hM t ht1 (lt_trans ht2 h2)
      have hl := log_one_add_inv_le t (by unfold X0 at hX0; omega)
      have hl0 : 0 ≤ Real.log (1 + 1 / (t : ℝ)) := by
        have : 0 ≤ 1 / (t : ℝ) := by positivity
        exact Real.log_nonneg (by linarith)
      calc |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ η * t * (1 / t) :=
            mul_le_mul hMt hl hl0 (le_trans (abs_nonneg _) hMt)
        _ = η * 1 := by field_simp
    linarith
  have hη0 : 0 ≤ η := by
    have := hM Dlo le_rfl hlt
    have : 0 ≤ η * Dlo := le_trans (abs_nonneg _) this
    exact nonneg_of_mul_nonneg_left this hDlo
  have hMn : |M n| / n ≤ η := by rw [div_le_iff₀ hnpos]; exact hM n h1 h2
  have hlogn : Real.log n / n ≤ Lp / Dlo := by
    have h3 : Real.log n ≤ Lp := (Real.log_le_log hnpos (by linarith)).trans hLp
    have h4 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 1 ≤ Dlo)
      linarith)
    calc Real.log n / n ≤ Lp / n := div_le_div_of_nonneg_right h3 hnpos.le
      _ ≤ Lp / Dlo := div_le_div_of_nonneg_left (le_trans h4 h3) hDlo hn
  have hmax : (I0B + T + η * ((n : ℝ) - Dlo)) / n ≤
      max ((I0B + T) / Dlo) ((I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi) := by
    set c := I0B + T - η * Dlo
    have e1 : (I0B + T + η * ((n : ℝ) - Dlo)) / n = η + c / n := by field_simp; ring
    have e2 : (I0B + T) / Dlo = η + c / Dlo := by field_simp; ring
    have hDhi : (0 : ℝ) < Dhi := by linarith
    have e3 : (I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi = η + c / Dhi := by field_simp; ring
    rw [e1, e2, e3]
    rcases le_or_gt 0 c with hc | hc
    · apply le_max_of_le_left
      have : c / n ≤ c / Dlo := div_le_div_of_nonneg_left hc hDlo hn
      linarith
    · apply le_max_of_le_right
      have : c / n ≤ c / Dhi := by
        rw [div_le_div_iff₀ hnpos hDhi]
        nlinarith
      linarith
  have hSn' : S n / n ≤ (I0B + T + η * ((n : ℝ) - Dlo)) / n :=
    div_le_div_of_nonneg_right hSn hnpos.le
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ Lp := (Real.log_le_log (by positivity) hnDhi).trans hLp
  have hlog10 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  calc |msum n| * Real.log (n + 1)
      ≤ (|M n| / n + S n / n + Real.log n / n) * Real.log (n + 1) :=
        mul_le_mul_of_nonneg_right hEM hlog10
    _ ≤ (η + max ((I0B + T) / Dlo) ((I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi) + Lp / Dlo) * Lp := by
        apply mul_le_mul _ hlog1 hlog10
        · have hT0 : 0 ≤ T := le_trans (sum_nonneg fun t _ => mul_nonneg (abs_nonneg _)
            (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
                                 linarith))) hT
          have hLp0 : 0 ≤ Lp := le_trans hlog10 hlog1
          have h1 : 0 ≤ (I0B + T) / Dlo := div_nonneg (by unfold I0B; linarith) hDlo.le
          have h2 := le_max_left ((I0B + T) / Dlo) ((I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi)
          have h3 : 0 ≤ Lp / Dlo := div_nonneg hLp0 hDlo.le
          linarith
        · linarith
    _ = _ := by ring

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.Step


