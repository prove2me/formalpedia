-- Prove2me | Definitions.hex_2d.hex_cd.Def_TG23bC3Pub
-- name    : TG23bC3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T02:44:33.230475+00:00
-- url     : https://prove2.me/theorems/2dcdbd50-42b2-5c5d-a39a-691be1ce9286
-- title:
--   TG23bC3 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack TG23bC3 for verify import.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_fe.hex_59.Def_TG22C3Pub
import Definitions.hex_f1.hex_a2.Def_TG_Small
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/H2Bound.lean ====

/-!
# `H₂ ≤ 2/π²` [H, (5.37)] and the corrected [H, (5.36)], checked by the kernel

By [H, (5.19)] (`integral_g2`), `T₂(S)` is a finite sum over `(s, r₁, r₂)` with `s max(r₁, r₂) ≤ S`
of `c(r₁, r₂)/s · (1 − max(1/2, s max(r₁, r₂)/S))`. On `[n, n+1)` each term is either constant or
of the form `a + b/S`, so `T₂(S) = α_n + β_n/S` with rationals `α_n, β_n` (`T2_eq`); the kernel
evaluates them for `n ≤ 15` (`ab_tab`, data from `scripts/gen_h2_tables.py`).

* `H2_le`: `α_n + β_n/S` is monotone in `S`, so `T₂ ≤ 1/2` on `[1, 16)` follows from the
  endpoints.
* `integral_H2_le`: `∫_n^b H₂(S)/S dS = (4/π²)(α_n log(b/n) + β_n (1/n − 1/b))` on each piece. With
  `d(T) = ∫₁ᵀ H₂/S − 0.15107 log T`:
  * on `[2, 15]`, `H₂ ≥ 0.15107`, so `d(T) ≤ d(⌊T⌋ + 1)`;
  * on `[1, 2]` and `[15, 16]`, elementary bounds for `log` are used;
  * for `T ≥ 16`, `d` is constant.

  The values `d(m)`, `3 ≤ m ≤ 16`, are bounded with `log j` to `10⁻⁹` (checked as in
  `Prelim/SmallMertens.lean`) and `π` to `10⁻²⁰` (Mathlib). The largest bound is `0.0230978`, on
  `[15, 16]`.
-/

open Real Finset MeasureTheory
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs
open TernaryGoldbach.Prelim

namespace H2B

/-! ### `T₂ = α + β/S` on `[n, n+1)` -/

def muZ : List ℤ := [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1]
def sigN : List ℕ := [0, 1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24]

theorem mu_tab : ∀ r ∈ range 16, μ r = muZ.getD r 0 := by decide +kernel
theorem sig_tab : ∀ r ∈ range 16, σ 1 r = sigN.getD r 0 := by decide +kernel

/-- The coefficient `μ(r₁)μ(r₂)/(σ(r₁)σ(r₂))` of `g₂` (for coprime odd `r₁, r₂`), from the tables. -/
def cf (r₁ r₂ : ℕ) : ℚ := if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
    ((muZ.getD r₁ 0 * muZ.getD r₂ 0 : ℤ) : ℚ) / ((sigN.getD r₁ 0 * sigN.getD r₂ 0 : ℕ) : ℚ) else 0

theorem cf_eq {r₁ r₂ : ℕ} (h₁ : r₁ ≤ 15) (h₂ : r₂ ≤ 15) :
    (if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
      (μ r₁ : ℝ) * μ r₂ / ((σ 1 r₁ : ℝ) * σ 1 r₂) else 0) = (cf r₁ r₂ : ℝ) := by
  unfold cf
  split_ifs
  · rw [mu_tab r₁ (mem_range.2 (by omega)), mu_tab r₂ (mem_range.2 (by omega)),
      sig_tab r₁ (mem_range.2 (by omega)), sig_tab r₂ (mem_range.2 (by omega))]
    push_cast; ring
  · simp

/-- The `(s, r₁, r₂)` term of `α_n`. -/
def aT (n s r₁ r₂ : ℕ) : ℚ :=
  cf r₁ r₂ * (if 2 * s * max r₁ r₂ ≤ n then 1 / (2 * (s : ℚ)) else 1 / (s : ℚ))

/-- The `(s, r₁, r₂)` term of `β_n`. -/
def bT (n s r₁ r₂ : ℕ) : ℚ :=
  cf r₁ r₂ * (if 2 * s * max r₁ r₂ ≤ n then 0 else -((max r₁ r₂ : ℕ) : ℚ))

def alphaQ (n : ℕ) : ℚ := ∑ s ∈ Icc 1 n,
  if Odd s then ∑ r₁ ∈ Icc 1 (n / s), ∑ r₂ ∈ Icc 1 (n / s), aT n s r₁ r₂ else 0

def betaQ (n : ℕ) : ℚ := ∑ s ∈ Icc 1 n,
  if Odd s then ∑ r₁ ∈ Icc 1 (n / s), ∑ r₂ ∈ Icc 1 (n / s), bT n s r₁ r₂ else 0

theorem term_eq {n s r₁ r₂ : ℕ} (hs : 1 ≤ s) (h₁ : r₁ ≤ 15) (h₂ : r₂ ≤ 15) {S : ℝ}
    (hn : (n : ℝ) ≤ S) (hn' : S < n + 1) (hS : 0 < S) :
    1 / (s : ℝ) * ((if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
        (μ r₁ : ℝ) * μ r₂ / ((σ 1 r₁ : ℝ) * σ 1 r₂) else 0) * wM (S / s) r₁ r₂) =
      (aT n s r₁ r₂ : ℝ) + (bT n s r₁ r₂ : ℝ) / S := by
  rw [cf_eq h₁ h₂]
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hw : max ((r₁ : ℝ) / (S / s)) ((r₂ : ℝ) / (S / s)) = ((max r₁ r₂ : ℕ) : ℝ) * s / S := by
    rw [max_div_div_right (div_pos hS hs0).le, Nat.cast_max]; field_simp
  unfold wM aT bT
  rw [hw]
  split_ifs with hc
  · have h1 : ((2 * s * max r₁ r₂ : ℕ) : ℝ) ≤ n := by exact_mod_cast hc
    have h2 : ((max r₁ r₂ : ℕ) : ℝ) * s / S ≤ 1 / 2 := by
      rw [div_le_iff₀ hS]; push_cast at h1 ⊢; linarith
    rw [max_eq_left h2]; push_cast; field_simp; ring
  · have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((2 * s * max r₁ r₂ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 * s * max r₁ r₂)
    have h2 : 1 / 2 < ((max r₁ r₂ : ℕ) : ℝ) * s / S := by
      rw [lt_div_iff₀ hS]; push_cast at h1 ⊢; linarith
    rw [max_eq_right h2.le]; push_cast; field_simp; ring

/-- **`T₂(S) = α_n + β_n/S` on `[n, n+1)`**, `1 ≤ n ≤ 15`. -/
theorem T2_eq {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 15) {S : ℝ} (h1 : (n : ℝ) ≤ S) (h2 : S < n + 1) :
    T2 S = alphaQ n + betaQ n / S := by
  have hS : 0 < S := lt_of_lt_of_le (by exact_mod_cast hn1) h1
  have hfl : ⌊S⌋₊ = n := (Nat.floor_eq_iff hS.le).2 ⟨h1, h2⟩
  unfold T2 alphaQ betaQ
  rw [hfl, Rat.cast_sum, Rat.cast_sum, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hs1, hsn⟩ := mem_Icc.1 hs
  split_ifs with ho
  · have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    simp_rw [mul_div_assoc]
    rw [integral_g2 (div_pos hS hs0), Nat.floor_div_natCast, hfl, mul_sum, Rat.cast_sum,
      Rat.cast_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun r₁ hr₁ => ?_
    rw [mul_sum, Rat.cast_sum, Rat.cast_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun r₂ hr₂ => ?_
    have hd : n / s ≤ 15 := (Nat.div_le_self n s).trans hn
    exact term_eq hs1 ((mem_Icc.1 hr₁).2.trans hd) ((mem_Icc.1 hr₂).2.trans hd) h1 h2 hS
  · simp

/-- `(α_n, β_n)` for `n ≤ 15` (`scripts/gen_h2_tables.py`). -/
def abT : List (ℚ × ℚ) := [(0/1, 0/1), (1/1, -1/1), (1/2, 0/1), (1/3, 1/2), (1/3, 1/2), (17/60, 3/4), (11/30, 1/4), (611/1680, 13/48), (611/1680, 13/48), (1553/5040, 37/48), (1679/5040, 25/48), (9637/27720, 13/36), (9637/27720, 13/36), (16712/45045, 29/504), (536929/1441440, 37/1008), (113819/360360, 1787/2016)]

def al (n : ℕ) : ℚ := (abT.getD n (0, 0)).1
def be (n : ℕ) : ℚ := (abT.getD n (0, 0)).2

theorem ab_tab1 : ∀ n ∈ Icc 1 8, alphaQ n = al n ∧ betaQ n = be n := by decide +kernel
theorem ab_tab2 : ∀ n ∈ Icc 9 12, alphaQ n = al n ∧ betaQ n = be n := by decide +kernel
theorem ab_tab3 : ∀ n ∈ Icc 13 15, alphaQ n = al n ∧ betaQ n = be n := by decide +kernel

theorem ab_tab {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 15) : alphaQ n = al n ∧ betaQ n = be n := by
  rcases le_or_gt n 8 with h | h
  · exact ab_tab1 n (mem_Icc.2 ⟨h1, h⟩)
  rcases le_or_gt n 12 with h' | h'
  · exact ab_tab2 n (mem_Icc.2 ⟨h, h'⟩)
  · exact ab_tab3 n (mem_Icc.2 ⟨h', h2⟩)

theorem T2_eq' {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 15) {S : ℝ} (h1 : (n : ℝ) ≤ S) (h2 : S < n + 1) :
    T2 S = al n + be n / S := by
  rw [T2_eq hn1 hn h1 h2, (ab_tab hn1 hn).1, (ab_tab hn1 hn).2]

/-- Positivity and `≤ 1/2` at both ends of each piece. -/
theorem ends_ok : ∀ n ∈ Icc 1 15, 0 ≤ al n ∧ 0 ≤ al n + be n / n ∧ 0 ≤ al n + be n / (n + 1) ∧
    al n + be n / n ≤ 1 / 2 ∧ al n + be n / (n + 1) ≤ 1 / 2 := by decide +kernel

theorem between {α β p q x : ℝ} (hp : 0 < p) (hpx : p ≤ x) (hxq : x ≤ q) :
    α + β / x ≤ max (α + β / p) (α + β / q) ∧ min (α + β / p) (α + β / q) ≤ α + β / x := by
  have hx : 0 < x := hp.trans_le hpx
  rcases le_total 0 β with hβ | hβ
  · have h1 : β / x ≤ β / p := div_le_div_of_nonneg_left hβ hp hpx
    have h2 : β / q ≤ β / x := div_le_div_of_nonneg_left hβ hx hxq
    exact ⟨le_max_of_le_left (by linarith), min_le_of_right_le (by linarith)⟩
  · have h1 : (-β) / x ≤ (-β) / p := div_le_div_of_nonneg_left (by linarith) hp hpx
    have h2 : (-β) / q ≤ (-β) / x := div_le_div_of_nonneg_left (by linarith) hx hxq
    rw [neg_div, neg_div] at h1 h2
    exact ⟨le_max_of_le_right (by linarith), min_le_of_left_le (by linarith)⟩

theorem piece_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 15) {S : ℝ} (h1 : (n : ℝ) ≤ S)
    (h2 : S ≤ n + 1) : 0 ≤ (al n : ℝ) + be n / S ∧ (al n : ℝ) + be n / S ≤ 1 / 2 := by
  obtain ⟨-, p1, p2, q1, q2⟩ := ends_ok n (mem_Icc.2 ⟨hn1, hn⟩)
  have hb := between (α := (al n : ℝ)) (β := be n) (by exact_mod_cast hn1 : (0 : ℝ) < n) h1 h2
  have e1 := (Rat.cast_le (K := ℝ)).2 p1
  have e2 := (Rat.cast_le (K := ℝ)).2 p2
  have f1 := (Rat.cast_le (K := ℝ)).2 q1
  have f2 := (Rat.cast_le (K := ℝ)).2 q2
  push_cast at e1 e2 f1 f2
  exact ⟨(le_min e1 e2).trans hb.2, hb.1.trans (max_le f1 f2)⟩

theorem H2_piece {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 15) {S : ℝ} (h1 : (n : ℝ) ≤ S) (h2 : S < n + 1) :
    H2 S = 4 / π ^ 2 * ((al n : ℝ) + be n / S) := by
  have hS16 : S < 16 := by have : (n : ℝ) ≤ 15 := by exact_mod_cast hn
                           linarith
  unfold H2
  rw [if_pos hS16, T2_eq' hn1 hn h1 h2, max_eq_left (piece_bounds hn1 hn h1 h2.le).1]

end H2B

open H2B in
/-- **[H, (5.37)]**: `H₂(S) ≤ 2/π²`, i.e. `T₂(S) ≤ 1/2` on `[1, 16)` (kernel-checked). -/
theorem H2_le (S : ℝ) : H2 S ≤ 2 / π ^ 2 := by
  have hpi : 0 < π ^ 2 := by positivity
  rcases lt_or_ge S 1 with hS | hS
  · rw [H2_eq_zero_of_lt_one hS]; positivity
  rcases lt_or_ge S 16 with h16 | h16
  · have hn1 : 1 ≤ ⌊S⌋₊ := Nat.le_floor (by exact_mod_cast hS)
    have hn15 : ⌊S⌋₊ ≤ 15 := Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).2 (by norm_num; linarith))
    have h1 : (⌊S⌋₊ : ℝ) ≤ S := Nat.floor_le (by linarith)
    have h2 : S < ⌊S⌋₊ + 1 := Nat.lt_floor_add_one S
    rw [H2_piece hn1 hn15 h1 h2]
    have := (piece_bounds hn1 hn15 h1 h2.le).2
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpi]; linarith
  · unfold H2; rw [if_neg (not_lt.2 h16)]
    have := Real.pi_lt_d2
    rw [le_div_iff₀ hpi]; nlinarith [Real.pi_pos]

/-- `S ↦ H₂(S)/S` is interval integrable on every interval (`H₂` is measurable, `0 ≤ H₂ ≤ 2/π²`,
`H₂ = 0` on `(-∞, 1)`). -/
theorem intervalIntegrable_H2_div' (a b : ℝ) :
    IntervalIntegrable (fun S => H2 S / S) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    ((measurable_H2.div measurable_id).aestronglyMeasurable) (2 / π ^ 2) ?_
  refine Filter.Eventually.of_forall fun S => ?_
  rw [Real.norm_eq_abs]
  rcases lt_or_ge S 1 with hS | hS
  · rw [H2_eq_zero_of_lt_one hS, zero_div, abs_zero]; positivity
  · rw [abs_div, abs_of_nonneg (H2_nonneg S), abs_of_pos (by linarith)]
    calc H2 S / S ≤ H2 S / 1 := div_le_div_of_nonneg_left (H2_nonneg S) one_pos hS
      _ = H2 S := div_one _
      _ ≤ _ := H2_le S

theorem intervalIntegrable_H2_div (T : ℝ) :
    IntervalIntegrable (fun S => H2 S / S) MeasureTheory.volume 1 T :=
  intervalIntegrable_H2_div' 1 T

namespace H2B

/-! ### The integral on each piece -/

theorem integral_piece {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 15) {a b : ℝ} (ha : (n : ℝ) ≤ a)
    (hab : a ≤ b) (hb : b ≤ n + 1) :
    ∫ S in a..b, H2 S / S =
      4 / π ^ 2 * ((al n : ℝ) * Real.log (b / a) + be n * (1 / a - 1 / b)) := by
  set k := 4 / π ^ 2
  set α : ℝ := (al n : ℝ)
  set β : ℝ := (be n : ℝ)
  have ha0 : 0 < a := lt_of_lt_of_le (by exact_mod_cast hn1) ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hcongr : ∫ S in a..b, H2 S / S = ∫ S in a..b, k * (α + β / S) / S := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun S hS => ?_
    rw [H2_piece hn1 hn (ha.trans hS.1.le) (lt_of_lt_of_le hS.2 hb)]
  rw [hcongr]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun S => k * (α * Real.log S - β * S⁻¹))
      (k * (α + β / x) / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := ha0.trans_le hx.1
    have h1 := (((Real.hasDerivAt_log hx0.ne').const_mul α).sub
      ((hasDerivAt_inv hx0.ne').const_mul β)).const_mul k
    exact h1.congr_deriv (by ring_nf)
  have hint : IntervalIntegrable (fun S => k * (α + β / S) / S) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x hx => ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := (ha0.trans_le hx.1).ne'
    fun_prop (disch := exact hx0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_div hb0.ne' ha0.ne']
  ring

theorem integral_ge16 {a b : ℝ} (ha : 16 ≤ a) (hab : a ≤ b) :
    ∫ S in a..b, H2 S / S = 0.15107 * Real.log (b / a) := by
  have ha0 : 0 < a := by linarith
  rw [intervalIntegral.integral_congr (g := fun S => 0.15107 * S⁻¹) (fun S hS => ?_)]
  · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (by linarith)]
  · rw [Set.uIcc_of_le hab] at hS
    simp only
    unfold H2; rw [if_neg (by linarith [hS.1]), div_eq_mul_inv]

/-- `∫ₙⁿ⁺¹ H₂/S` for an integer `n`. -/
noncomputable def P (j : ℕ) : ℝ :=
  4 / π ^ 2 * ((al j : ℝ) * Real.log (((j : ℝ) + 1) / j) + be j * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)))

theorem integral_int : ∀ m : ℕ, 1 ≤ m → m ≤ 16 →
    ∫ S in (1 : ℝ)..m, H2 S / S = ∑ i ∈ range (m - 1), P (i + 1)
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, _ => by simp
  | m + 2, _, hm => by
    have ih := integral_int (m + 1) (by omega) (by omega)
    rw [show m + 1 - 1 = m by omega] at ih
    rw [show m + 2 - 1 = m + 1 by omega, sum_range_succ, ← ih,
      ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_H2_div' 1 (m + 1 : ℕ))
        (intervalIntegrable_H2_div' ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ))]
    congr 1
    have e : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e, integral_piece (n := m + 1) (by omega) (by omega) le_rfl (by linarith) le_rfl, P]

/-! ### Rational data: `log j` and `k = 4/π²` -/

def loN : List ℕ := [0, 0, 693147177, 1098612285, 1386294358, 1609437909, 1791759466, 1945910146, 2079441538, 2197224574, 2302585089, 2397895269, 2484906646, 2564949354, 2639057326, 2708050198, 2772588719]
def hiN : List ℕ := [0, 1, 693147184, 1098612292, 1386294365, 1609437916, 1791759473, 1945910153, 2079441545, 2197224581, 2302585096, 2397895276, 2484906653, 2564949361, 2639057333, 2708050205, 2772588726]

def loQ (j : ℕ) : ℚ := (loN.getD j 0 : ℚ) / 10 ^ 9
def hiQ (j : ℕ) : ℚ := (hiN.getD j 0 : ℚ) / 10 ^ 9

theorem lo_ok : ∀ j ∈ Icc 1 16, TernaryGoldbach.Prelim.Small.chkLow (loN.getD j 0) (10 ^ 9) j = true := by decide +kernel

theorem hi_ok : ∀ j ∈ Icc 1 16, TernaryGoldbach.Prelim.Small.chkStep (hiN.getD j 0) (10 ^ 9) 1 j = true := by decide +kernel

/-- Kernel-checked lower bound `loQ(j) ≤ log j` for `1 ≤ j ≤ 16`. -/
theorem log_lo {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 16) : (loQ j : ℝ) ≤ Real.log j := by
  have := TernaryGoldbach.Prelim.Small.le_log_of_chk (by norm_num) (by omega) (lo_ok j (mem_Icc.2 ⟨h1, h2⟩))
  have e : ((loQ j : ℚ) : ℝ) = ((loN.getD j 0 : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ) := by
    unfold loQ; push_cast; ring
  rw [e]; exact this

/-- Kernel-checked upper bound `log j < hiQ(j)` for `1 ≤ j ≤ 16`. -/
theorem log_hi {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 16) : Real.log j < (hiQ j : ℝ) := by
  have := TernaryGoldbach.Prelim.Small.log_lt_of_chk (by norm_num) (by omega) (hi_ok j (mem_Icc.2 ⟨h1, h2⟩))
  rw [Nat.cast_one, mul_one] at this
  have e : ((hiQ j : ℚ) : ℝ) = ((hiN.getD j 0 : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ) := by
    unfold hiQ; push_cast; ring
  rw [e]; exact this

def kHi : ℚ := 4 / (314159265358979323846 / 10 ^ 20) ^ 2
def kLo : ℚ := 4 / (314159265358979323847 / 10 ^ 20) ^ 2
def c0 : ℚ := 15107 / 100000

theorem k_hi : 4 / π ^ 2 ≤ (kHi : ℝ) := by
  have h : (314159265358979323846 / 10 ^ 20 : ℝ) < π := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  unfold kHi; push_cast
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) h.le 2)

theorem k_lo : (kLo : ℝ) ≤ 4 / π ^ 2 := by
  have h : π < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  unfold kLo; push_cast
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ Real.pi_pos.le h.le 2)

theorem c0_eq : ((c0 : ℚ) : ℝ) = 0.15107 := by unfold c0; push_cast; norm_num

/-- Upper bound for `P j / k`. -/
def Pu (j : ℕ) : ℚ := al j * (hiQ (j + 1) - loQ j) + be j * (1 / j - 1 / (j + 1))
def PU (m : ℕ) : ℚ := ∑ i ∈ range (m - 1), Pu (i + 1)

/-- The extra term on `[15, 16]`. -/
def E15 : ℚ := max 0 (kHi * (al 15 + be 15 / 15) - c0) / 16

theorem E15_nonneg : 0 ≤ E15 := div_nonneg (le_max_left _ _) (by norm_num)

/-- **The rational checks.** -/
theorem D_ok : ∀ m ∈ Icc 3 16, 0 ≤ PU m ∧
    kHi * PU m - c0 * loQ m + (if m = 15 then E15 else 0) ≤ 231 / 10000 := by decide +kernel

theorem mono_ok : ∀ n ∈ Icc 2 14, 0 ≤ be n ∧ c0 ≤ kLo * (al n + be n / (n + 1)) := by
  decide +kernel

theorem misc_ok : al 1 = 1 ∧ be 1 = -1 ∧ kHi * al 15 ≤ c0 ∧ kHi / 3 < c0 ∧
    kHi / 3 - 5 * c0 / 6 ≤ 231 / 10000 ∧ 2 * c0 ≤ kLo := by decide +kernel

/-! ### Assembling -/

theorem P_le {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 15) : P j ≤ 4 / π ^ 2 * (Pu j : ℝ) := by
  have hk : 0 < 4 / π ^ 2 := by positivity
  have ha : (0 : ℝ) ≤ al j := by exact_mod_cast (ends_ok j (mem_Icc.2 ⟨h1, h2⟩)).1
  have hj : (0 : ℝ) < j := by exact_mod_cast h1
  have hL : Real.log (((j : ℝ) + 1) / j) ≤ (hiQ (j + 1) : ℝ) - loQ j := by
    rw [Real.log_div (by positivity) hj.ne']
    have := log_hi (j := j + 1) (by omega) (by omega)
    have := log_lo h1 (by omega)
    push_cast at *; linarith
  unfold P Pu
  apply mul_le_mul_of_nonneg_left _ hk.le
  push_cast
  have := mul_le_mul_of_nonneg_left hL ha
  linarith

theorem D_le {m : ℕ} (h3 : 3 ≤ m) (h16 : m ≤ 16) :
    (∫ S in (1 : ℝ)..m, H2 S / S) - 0.15107 * Real.log m ≤
      (kHi * PU m - c0 * loQ m : ℚ) := by
  obtain ⟨hPU, -⟩ := D_ok m (mem_Icc.2 ⟨h3, h16⟩)
  rw [integral_int m (by omega) h16]
  have hsum : ∑ i ∈ range (m - 1), P (i + 1) ≤ 4 / π ^ 2 * (PU m : ℝ) := by
    unfold PU; push_cast; rw [mul_sum]
    exact sum_le_sum fun i hi => P_le (by omega) (by have := mem_range.1 hi; omega)
  have hk := mul_le_mul_of_nonneg_right k_hi (by exact_mod_cast hPU : (0 : ℝ) ≤ PU m)
  have hl := log_lo (j := m) (by omega) h16
  have hc : (0.15107 : ℝ) * (loQ m : ℝ) ≤ 0.15107 * Real.log m := by nlinarith
  push_cast
  rw [c0_eq]
  linarith

end H2B

open H2B in
/-- **[H, (5.36)], corrected**: `∫₁ᵀ H₂(S)/S dS ≤ 0.15107 log T + 0.0231` for `T ≥ 1`.

[H, (5.36)] states this without the `+ 0.0231`. That is false: it inherits an error in [H, (5.32)]
for `v = 2`, where `∫₁⁴ T₂(S)/S dS = 0.53344 > 0.37273 log 4` (see `HYPOTHESES.md`). The supremum of
`∫₁ᵀ H₂/S − 0.15107 log T` is `0.023059…`, at `T ≈ 15.58`. -/
theorem integral_H2_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ S in (1 : ℝ)..T, H2 S / S ≤ 0.15107 * Real.log T + 0.0231 := by
  obtain ⟨ma1, mb1, m15, mk3, mk5, mk2⟩ := misc_ok
  have kh := k_hi
  have kl := k_lo
  have hk0 : 0 < 4 / π ^ 2 := by positivity
  have hc : ((c0 : ℚ) : ℝ) = 0.15107 := c0_eq
  have hT0 : 0 < T := by linarith
  have hD : ∀ m : ℕ, 3 ≤ m → m ≤ 16 →
      (∫ S in (1 : ℝ)..m, H2 S / S) - 0.15107 * Real.log m + (if m = 15 then (E15 : ℝ) else 0) ≤
        0.0231 := by
    intro m h3 h16
    have h1 := D_le h3 h16
    have h2 := (D_ok m (mem_Icc.2 ⟨h3, h16⟩)).2
    have h2' : ((kHi * PU m - c0 * loQ m + (if m = 15 then E15 else 0) : ℚ) : ℝ) ≤
        ((231 / 10000 : ℚ) : ℝ) := by exact_mod_cast h2
    split_ifs at h2' ⊢ <;> push_cast at h1 h2' ⊢ <;> linarith
  rcases le_or_gt T 2 with hT2 | hT2
  · -- `[1, 2]`: `T₂ = 1 − 1/S`
    rw [integral_piece (n := 1) le_rfl (by norm_num) (by norm_num) hT (by norm_num; linarith)]
    rw [ma1, mb1, div_one]
    push_cast
    set k := 4 / π ^ 2
    have hkc : k / 3 < 0.15107 := by
      have : ((kHi / 3 : ℚ) : ℝ) < ((c0 : ℚ) : ℝ) := by exact_mod_cast mk3
      push_cast at this; rw [hc] at this; linarith
    have hk2 : k / 3 - 5 * 0.15107 / 6 ≤ (0.0231 : ℝ) := by
      have : ((kHi / 3 - 5 * c0 / 6 : ℚ) : ℝ) ≤ ((231 / 10000 : ℚ) : ℝ) := by exact_mod_cast mk5
      push_cast at this; rw [hc] at this; linarith
    have hlog := Real.log_le_sub_one_of_pos hT0
    have hk2c : 2 * 0.15107 ≤ k := by
      have : ((2 * c0 : ℚ) : ℝ) ≤ ((kLo : ℚ) : ℝ) := by exact_mod_cast mk2
      push_cast at this; rw [hc] at this; linarith
    have hkc' : 0.15107 ≤ k := by linarith
    rcases le_or_gt T (3 / 2) with h32 | h32
    · -- `(k − c) log T − k (1 − 1/T) ≤ (T − 1)(k/3 − c) ≤ 0`
      have hinv : (2 / 3 : ℝ) ≤ 1 / T := by rw [le_div_iff₀ hT0]; linarith
      have e1 : k * ((T - 1) * (2 / 3)) ≤ k * (1 - 1 / T) := by
        have h' : (T - 1) * (2 / 3) ≤ (T - 1) * (1 / T) :=
          mul_le_mul_of_nonneg_left hinv (by linarith)
        have e : 1 - 1 / T = (T - 1) * (1 / T) := by field_simp
        rw [e]; exact mul_le_mul_of_nonneg_left h' hk0.le
      have e2 : (k - 0.15107) * Real.log T ≤ (k - 0.15107) * (T - 1) :=
        mul_le_mul_of_nonneg_left hlog (by linarith)
      nlinarith
    · -- `log T ≤ 2T/3 − 1/2` and `1/T ≤ 7/6 − T/3`
      have hl : Real.log T ≤ 2 * T / 3 - 1 / 2 := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * T / 3 by positivity)
        have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
        have e : Real.log T = Real.log (3 / 2) + Real.log (2 * T / 3) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
        linarith
      have hi : 1 / T ≤ 7 / 6 - T / 3 := by
        rw [div_le_iff₀ hT0]; nlinarith
      have e2 : (k - 0.15107) * Real.log T ≤ (k - 0.15107) * (2 * T / 3 - 1 / 2) :=
        mul_le_mul_of_nonneg_left hl (by linarith)
      have e3 : k * (1 / T) ≤ k * (7 / 6 - T / 3) := mul_le_mul_of_nonneg_left hi hk0.le
      have e4 : (k - 2 * 0.15107) * T ≤ (k - 2 * 0.15107) * 2 :=
        mul_le_mul_of_nonneg_left hT2 (by linarith)
      nlinarith
  rcases lt_or_ge T 16 with hT16 | hT16
  · obtain ⟨n, hn⟩ : ∃ n, ⌊T⌋₊ = n := ⟨_, rfl⟩
    have hn2 : 2 ≤ n := by rw [← hn]; exact Nat.le_floor (by exact_mod_cast hT2.le)
    have hn15 : n ≤ 15 := by
      rw [← hn]; exact Nat.le_of_lt_succ ((Nat.floor_lt hT0.le).2 (by norm_num; linarith))
    have h1 : (n : ℝ) ≤ T := by rw [← hn]; exact Nat.floor_le hT0.le
    have h2 : T < n + 1 := by rw [← hn]; exact Nat.lt_floor_add_one T
    rcases lt_or_eq_of_le hn15 with hn14 | hn15'
    · -- `[n, n+1]`, `2 ≤ n ≤ 14`: `H₂ ≥ 0.15107`, so `d(T) ≤ d(n+1)`
      have hn14' : n ≤ 14 := by omega
      obtain ⟨hb0, hmono⟩ := mono_ok n (mem_Icc.2 ⟨hn2, hn14'⟩)
      have hD1 : (∫ S in (1 : ℝ)..((n + 1 : ℕ) : ℝ), H2 S / S) -
          0.15107 * Real.log ((n + 1 : ℕ) : ℝ) ≤ 0.0231 := by
        have h := hD (n + 1) (by omega) (by omega)
        have hE : (0 : ℝ) ≤ (E15 : ℝ) := Rat.cast_nonneg.2 E15_nonneg
        split_ifs at h <;> linarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_H2_div' 1 T) (intervalIntegrable_H2_div' T ((n + 1 : ℕ) : ℝ))
      have e : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [e, integral_piece (by omega) (by omega) h1 h2.le le_rfl] at hsplit
      rw [e] at hD1
      set k := 4 / π ^ 2
      set α : ℝ := (al n : ℝ)
      set β : ℝ := (be n : ℝ)
      have hβ : (0 : ℝ) ≤ β := Rat.cast_nonneg.2 hb0
      have hpos : (0 : ℝ) ≤ α + β / (n + 1) :=
        (piece_bounds (n := n) (by omega) hn15 (S := n + 1) (by linarith) le_rfl).1
      have hcm : (0.15107 : ℝ) ≤ k * (α + β / (n + 1)) := by
        have h := mono_ok n (mem_Icc.2 ⟨hn2, hn14'⟩)
        have : ((c0 : ℚ) : ℝ) ≤ ((kLo * (al n + be n / (n + 1)) : ℚ) : ℝ) := by exact_mod_cast hmono
        push_cast at this; rw [hc] at this
        exact this.trans (mul_le_mul_of_nonneg_right kl hpos)
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      have hx := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / T by positivity)
      have hL0 : 0 ≤ Real.log ((n + 1) / T) :=
        Real.log_nonneg (by rw [le_div_iff₀ hT0]; linarith)
      have hlogs : Real.log ((n + 1 : ℝ)) = Real.log T + Real.log ((n + 1) / T) := by
        rw [← Real.log_mul hT0.ne' (by positivity)]; congr 1; field_simp
      have hw : 1 / T - 1 / ((n : ℝ) + 1) = ((n + 1) / T - 1) / (n + 1) := by field_simp
      -- `c L ≤ k α L + k β L/(n+1) ≤ k α L + k β ((n+1)/T − 1)/(n+1)`
      have s1 : 0.15107 * Real.log ((n + 1) / T) ≤
          k * (α + β / (n + 1)) * Real.log ((n + 1) / T) := mul_le_mul_of_nonneg_right hcm hL0
      have s2 : β / (n + 1) * Real.log ((n + 1) / T) ≤ β / (n + 1) * ((n + 1) / T - 1) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have s3 : k * (β / (n + 1) * Real.log ((n + 1) / T)) ≤ k * (β / (n + 1) * ((n + 1) / T - 1)) :=
        mul_le_mul_of_nonneg_left s2 hk0.le
      rw [hw] at hsplit
      rw [hlogs] at hD1
      have : β * (((n + 1) / T - 1) / (n + 1)) = β / (n + 1) * ((n + 1) / T - 1) := by ring
      rw [this] at hsplit
      nlinarith
    · -- `[15, 16]`: `log(T/15) ≥ 1 − 15/T`
      rw [hn15'] at h1 h2
      push_cast at h1 h2
      have hD15 := hD 15 (by norm_num) (by norm_num)
      rw [if_pos rfl] at hD15
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_H2_div' 1 ((15 : ℕ) : ℝ)) (intervalIntegrable_H2_div' ((15 : ℕ) : ℝ) T)
      rw [integral_piece (n := 15) (by norm_num) le_rfl le_rfl h1 (by push_cast; linarith)] at hsplit
      push_cast at hsplit hD15
      set k := 4 / π ^ 2
      set α : ℝ := (al 15 : ℝ)
      set β : ℝ := (be 15 : ℝ)
      have hw0 : 0 ≤ 1 - 15 / T := by rw [sub_nonneg, div_le_one hT0]; linarith
      have hw1 : 1 - 15 / T ≤ 1 / 16 := by
        rw [sub_le_comm, le_div_iff₀ hT0]; linarith
      have hL : 1 - (T / 15)⁻¹ ≤ Real.log (T / 15) := Real.one_sub_inv_le_log_of_pos (by positivity)
      rw [inv_div] at hL
      have hkα : k * α ≤ 0.15107 := by
        have : ((kHi * al 15 : ℚ) : ℝ) ≤ ((c0 : ℚ) : ℝ) := by exact_mod_cast m15
        push_cast at this; rw [hc] at this
        have hα : (0 : ℝ) ≤ α := Rat.cast_nonneg.2 (ends_ok 15 (mem_Icc.2 ⟨by norm_num, le_rfl⟩)).1
        exact (mul_le_mul_of_nonneg_right kh hα).trans this
      have hpos : (0 : ℝ) ≤ α + β / 15 := by
        have := (piece_bounds (n := 15) (by norm_num) le_rfl (S := 15) (by norm_num) (by norm_num)).1
        exact this
      have hE : (k * (α + β / 15) - 0.15107) * (1 - 15 / T) ≤ (E15 : ℝ) := by
        have hm : k * (α + β / 15) - 0.15107 ≤ max 0 ((kHi : ℝ) * (α + β / 15) - 0.15107) :=
          le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right kh hpos])
        have hm0 : (0 : ℝ) ≤ max 0 ((kHi : ℝ) * (α + β / 15) - 0.15107) := le_max_left _ _
        have : (E15 : ℝ) = max 0 ((kHi : ℝ) * (α + β / 15) - 0.15107) / 16 := by
          unfold E15; push_cast; rw [hc]
        rw [this]
        calc (k * (α + β / 15) - 0.15107) * (1 - 15 / T)
            ≤ max 0 ((kHi : ℝ) * (α + β / 15) - 0.15107) * (1 - 15 / T) := by
              rcases le_total 0 (k * (α + β / 15) - 0.15107) with h | h
              · exact mul_le_mul_of_nonneg_right hm hw0
              · exact (mul_nonpos_of_nonpos_of_nonneg h hw0).trans (mul_nonneg hm0 hw0)
          _ ≤ max 0 ((kHi : ℝ) * (α + β / 15) - 0.15107) * (1 / 16) :=
              mul_le_mul_of_nonneg_left hw1 hm0
          _ = _ := by ring
      have hlogs : Real.log T = Real.log 15 + Real.log (T / 15) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have hw : 1 / (15 : ℝ) - 1 / T = (1 - 15 / T) / 15 := by field_simp
      rw [hw] at hsplit
      have s1 : (k * α - 0.15107) * Real.log (T / 15) ≤ (k * α - 0.15107) * (1 - 15 / T) :=
        mul_le_mul_of_nonpos_left hL (by linarith)
      rw [hlogs]
      nlinarith
  · -- `T ≥ 16`: `d` is constant
    have hD16 := hD 16 (by norm_num) le_rfl
    rw [if_neg (by norm_num), add_zero] at hD16
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_H2_div' 1 ((16 : ℕ) : ℝ)) (intervalIntegrable_H2_div' ((16 : ℕ) : ℝ) T)
    push_cast at hsplit hD16
    rw [integral_ge16 le_rfl hT16, Real.log_div hT0.ne' (by norm_num)] at hsplit
    rw [← hsplit]
    linarith

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeI2Sum.lean ====

/-!
# Type I totals [H, §6.2.2]: summing over `v` ((6.9)–(6.13))

We bound the sum over `v` in `typeI2_le_sum` explicitly for the case `|δ| ≤ 1/2c₂`.
-/

open Real Finset
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MinorArcs

/-- `d/φ(d) ≤ n/φ(n)` for `d | n`. -/
theorem div_totient_le_of_dvd {d n : ℕ} (h : d ∣ n) (hn : n ≠ 0) :
    (d : ℝ) / Nat.totient d ≤ n / Nat.totient n := by
  have hd : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.1 h)
  have hφd : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hd)
  have hφn : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)
  rw [div_le_div_iff₀ hφd hφn]
  have hf : ∀ p ∈ n.primeFactors, 0 ≤ 1 - (p : ℚ)⁻¹ ∧ 1 - (p : ℚ)⁻¹ ≤ 1 := by
    intro p hp
    have : (1 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact ⟨sub_nonneg.2 (inv_le_one_of_one_le₀ this), by
      have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
      linarith⟩
  have key : (d : ℚ) * Nat.totient n ≤ n * Nat.totient d := by
    rw [Nat.totient_eq_mul_prod_factors n, Nat.totient_eq_mul_prod_factors d,
      ← prod_sdiff (Nat.primeFactors_mono h hn)]
    have hgen : ∀ t : Finset ℕ, (∀ i, i ∈ t → i ∈ n.primeFactors) →
        ∏ i ∈ t, (1 - (i : ℚ)⁻¹) ≤ 1 := by
      intro t hmem
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        have ha_npf : a ∈ n.primeFactors := hmem a (by simp [has])
        have hsub : ∀ i, i ∈ s → i ∈ n.primeFactors := fun i hi => hmem i (by simp [has, hi])
        have hfa0 : 0 ≤ 1 - (a : ℚ)⁻¹ := (hf a ha_npf).1
        have hfa1 : 1 - (a : ℚ)⁻¹ ≤ 1 := (hf a ha_npf).2
        have hsa0 : 0 ≤ ∏ i ∈ s, (1 - (i : ℚ)⁻¹) := by
          exact prod_nonneg (fun i hi => (hf i (hsub i hi)).1)
        have hsa1 : ∏ i ∈ s, (1 - (i : ℚ)⁻¹) ≤ 1 := ih hsub
        rw [Finset.prod_insert has]
        nlinarith [mul_nonneg hfa0 hsa0, mul_le_mul hfa1 hsa1 (by linarith) (by linarith)]
    have h1 : ∏ p ∈ n.primeFactors \ d.primeFactors, (1 - (p : ℚ)⁻¹) ≤ 1 :=
      hgen (n.primeFactors \ d.primeFactors) (fun i hi => (Finset.mem_sdiff.mp hi).1)
    have h0 : 0 ≤ ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) :=
      prod_nonneg fun p hp => (hf p (Nat.primeFactors_mono h hn hp)).1
    have : (0 : ℚ) ≤ d * n := by positivity
    nlinarith [mul_nonneg (mul_nonneg this h0) (sub_nonneg.2 h1)]
  exact_mod_cast key

/-- `muBound` is antitone in `q` (along divisors) and monotone in `M`. -/
theorem muBound_anti {M₀ M : ℝ} {q' q : ℕ} (hM0 : 0 < M₀) (hM : M₀ ≤ M) (hq' : 1 ≤ q')
    (hqq : q' ∣ q) (hq : 1 ≤ q) : muBound M q' ≤ muBound M₀ q := by
  have hq'q : (q' : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hqq
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast hq'
  unfold muBound
  by_cases h : 2 * (q : ℝ) ^ 2 < M₀
  · have h' : 2 * (q' : ℝ) ^ 2 < M := by nlinarith
    rw [if_pos h, if_pos h']
    refine min_le_min le_rfl ?_
    have hlog : 0 < Real.log (M₀ / (2 * q ^ 2)) :=
      Real.log_pos (by rw [one_lt_div (by positivity)]; exact h)
    have hrat := div_totient_le_of_dvd (Nat.mul_dvd_mul_left 2 hqq) (by omega)
    push_cast at hrat
    refine div_le_div₀ (by positivity) (by linarith) hlog (Real.log_le_log (by positivity) ?_)
    exact div_le_div₀ (by linarith) hM (by positivity) (by nlinarith)
  · rw [if_neg h]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl

/-- `t log⁺(A/t) ≤ A/e`. -/
theorem mul_logPlus_div_le {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A) :
    t * logPlus (A / t) ≤ A / rexp 1 := by
  unfold logPlus
  rcases le_total (Real.log (A / t)) 0 with h | h
  · rw [max_eq_right h]; simp; positivity
  · rw [max_eq_left h]
    rcases hA.lt_or_eq with hA | rfl
    · have hy : 0 < A / t := by positivity
      have h1 := Real.log_le_sub_one_of_pos (show 0 < A / t / rexp 1 by positivity)
      rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      calc t * Real.log (A / t) ≤ t * (A / t / rexp 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
        _ = A / rexp 1 := by field_simp
    · simp

/-- `s log⁺(A/s) ≤ t log⁺(A/t) + t/e` for `0 < s ≤ t`. -/
theorem mul_logPlus_mono {s t A : ℝ} (hs : 0 < s) (hst : s ≤ t) (hA : 0 ≤ A) :
    s * logPlus (A / s) ≤ t * logPlus (A / t) + t / rexp 1 := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have h3 := mul_logPlus_div_le hs ht.le
  have hsplit : logPlus (A / s) ≤ logPlus (A / t) + logPlus (t / s) := by
    rcases hA.lt_or_eq with hA | rfl
    · unfold logPlus
      have : Real.log (A / s) = Real.log (A / t) + Real.log (t / s) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      rw [this]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    · simp [logPlus]
  calc s * logPlus (A / s) ≤ s * (logPlus (A / t) + logPlus (t / s)) :=
        mul_le_mul_of_nonneg_left hsplit hs.le
    _ = s * logPlus (A / t) + s * logPlus (t / s) := by ring
    _ ≤ t * logPlus (A / t) + t / rexp 1 := add_le_add
        (mul_le_mul_of_nonneg_right hst (logPlus_nonneg _)) h3

theorem cast_div_gcd (q v : ℕ) (hq : 1 ≤ q) :
    ((q / Nat.gcd q v : ℕ) : ℝ) = q / Nat.gcd q v := by
  rw [Nat.cast_div (Nat.gcd_dvd_left q v)]
  exact_mod_cast (Nat.gcd_pos_of_pos_left v hq).ne'

theorem one_le_div_gcd (q v : ℕ) (hq : 1 ≤ q) : 1 ≤ q / Nat.gcd q v :=
  (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left v hq)).2
    (by rw [one_mul]; exact Nat.le_of_dvd hq (Nat.gcd_dvd_left q v))

variable [Fact TernaryGoldbach.RamareMoebius] in
/-- [H, (6.6)], per `v`: (4.30) for `x/v`, `q_v = q/(q,v)`. Here `M₀ = min(Q/2V, U)`. -/
theorem bound_4_30_v_le {x δ Q U V : ℝ} {q v : ℕ} (hq : 1 ≤ q) (hx : 0 < x)
    (hδQ : |δ| * q * Q ≤ x) (hU : 0 < U) (hQ : 0 < Q) (hv : 1 ≤ v) (hvV : (v : ℝ) ≤ V) :
    bound_4_30 (x / v) δ (q / Nat.gcd q v) U ≤
      x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q * (Nat.gcd q v / v) +
        c₀ * (1 / 8 - 1 / (2 * π ^ 2)) / x * (U ^ 2 / q * v * Nat.gcd q v + (2 * U + q) * v) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hV : 0 < V := lt_of_lt_of_le hv0 hvV
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hg1 : (1 : ℝ) ≤ Nat.gcd q v := by exact_mod_cast Nat.gcd_pos_of_pos_left v hq
  have hqv1 := one_le_div_gcd q v hq
  have hqv := cast_div_gcd q v hq
  have hM0 : 0 < min (Q / (2 * V)) U := lt_min (by positivity) hU
  -- `M_v ≥ M₀`.
  have hM : min (Q / (2 * V)) U ≤ Mof (x / v) δ (q / Nat.gcd q v) U := by
    unfold Mof
    split_ifs with hδ
    · exact min_le_right _ _
    · refine min_le_min ?_ le_rfl
      have hδp : 0 < |δ| := abs_pos.2 hδ
      rw [hqv]
      have hgq : (q : ℝ) / Nat.gcd q v ≤ q := div_le_self hq0.le hg1
      have h1 : Q / V ≤ x / v / (|δ| * (q / Nat.gcd q v)) := by
        rw [div_le_div_iff₀ hV (by positivity)]
        calc Q * (|δ| * (q / Nat.gcd q v)) ≤ Q * (|δ| * q) := by gcongr
          _ = |δ| * q * Q := by ring
          _ ≤ x := hδQ
          _ = x / v * v := by field_simp
          _ ≤ x / v * V := by gcongr
      calc Q / (2 * V) = Q / V / 2 := by ring
        _ ≤ _ := by gcongr
  have hmu := (abs_muSum_one_le hqv1 (lt_of_lt_of_le hM0 hM)).trans (muBound_anti hM0 hM hqv1
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q v)) hq)
  have hmi : 0 ≤ minInv c₀ (π * δ) := by
    unfold minInv; split_ifs
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by norm_num [c₀]) (sq_nonneg _))
  have hpi : 0 ≤ 1 / 8 - 1 / (2 * π ^ 2) := by
    have := Real.pi_gt_three
    have := Real.pi_pos
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  unfold bound_4_30
  rw [hqv]
  have e1 : x / v / (2 * (q / Nat.gcd q v)) = x / (2 * q) * (Nat.gcd q v / v) := by
    field_simp
  have e2 : c₀ * (q / Nat.gcd q v) / (x / v) * (1 / 8 - 1 / (2 * π ^ 2)) *
      (U / (q / Nat.gcd q v) + 1) ^ 2 = c₀ * (1 / 8 - 1 / (2 * π ^ 2)) / x *
        (U ^ 2 / q * v * Nat.gcd q v + 2 * U * v + q / Nat.gcd q v * v) := by
    field_simp; ring
  rw [e1, e2]
  have hc : 0 ≤ c₀ * (1 / 8 - 1 / (2 * π ^ 2)) / x := by
    have : (0 : ℝ) < c₀ := by norm_num [c₀]
    positivity
  have hgq : (q : ℝ) / Nat.gcd q v * v ≤ q * v :=
    mul_le_mul_of_nonneg_right (div_le_self hq0.le hg1) hv0.le
  have h1 : x / (2 * q) * (Nat.gcd q v / v) * minInv c₀ (π * δ) *
      |muSum (Mof (x / v) δ (q / Nat.gcd q v) U) (q / Nat.gcd q v) (2 * (q / Nat.gcd q v))
        fun _ => 1| ≤
      x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q * (Nat.gcd q v / v) := by
    have : 0 ≤ x / (2 * q) * (Nat.gcd q v / v) * minInv c₀ (π * δ) := by positivity
    calc _ ≤ x / (2 * q) * (Nat.gcd q v / v) * minInv c₀ (π * δ) *
          muBound (min (Q / (2 * V)) U) q := mul_le_mul_of_nonneg_left hmu this
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_left (show U ^ 2 / q * v * Nat.gcd q v + 2 * U * v +
    q / Nat.gcd q v * v ≤ U ^ 2 / q * v * Nat.gcd q v + (2 * U + q) * v by nlinarith) hc
  linarith

/-- `c₊ = 1 + |η₂'|₁/(x/UV)` [H, (6.7)]. -/
noncomputable def cPlus (x U V : ℝ) : ℝ := 1 + eta2'L1 / (x / (U * V))

/-- The coefficient of `UV` in (6.13): `2√(c₀c₊)/π + 3c₊/(2ec₂)`. -/
noncomputable def coefUV (c : ℝ) : ℝ := 2 * √(c₀ * c) / π + 3 * c / (2 * c₂ * rexp 1)

/-- Our coefficient of `Q` in (6.13) (before the factor `1.0004`):
`√(c₀c₊)/π (log⁺(2U/q) + 1/e) + (2|η₂'|₁/π) max(1, log(c₀e³q²V/4π|η₂'|₁x))`
`+ 2√(3c₀c₊)/π + 3c₊/2c₂ + 55c₀c₂/6π²`. -/
noncomputable def coefQ (x : ℝ) (q : ℕ) (U V c : ℝ) : ℝ :=
  √(c₀ * c) / π * (logPlus (2 * U / q) + 1 / rexp 1) +
    2 * eta2'L1 / π * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 * V / (4 * π * eta2'L1 * x))) +
    (2 * √(3 * c₀ * c) / π + 3 * c / (2 * c₂) + 55 * c₀ * c₂ / (6 * π ^ 2))

/-- [H, (6.7)], per `v`: (4.31) for `x/v`, `q_v = q/(q,v)`. -/
theorem bound_4_31_v_le {x U V : ℝ} {q v : ℕ} (hq : 1 ≤ q) (hx : 0 < x) (hU : 0 < U)
    (hv : 1 ≤ v) (hvV : (v : ℝ) ≤ V) :
    bound_4_31 (x / v) (q / Nat.gcd q v) U ≤
      coefUV (cPlus x U V) * U + coefQ x q U V (cPlus x U V) * q := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hV : 0 < V := lt_of_lt_of_le hv0 hvV
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hg1 : (1 : ℝ) ≤ Nat.gcd q v := by exact_mod_cast Nat.gcd_pos_of_pos_left v hq
  have hqv := cast_div_gcd q v hq
  have hqv1 : (1 : ℝ) ≤ ((q / Nat.gcd q v : ℕ) : ℝ) := by exact_mod_cast one_le_div_gcd q v hq
  have hqvq : ((q / Nat.gcd q v : ℕ) : ℝ) ≤ q := by rw [hqv]; exact div_le_self hq0.le hg1
  have hL := eta2'L1_pos
  have hc0 : (0 : ℝ) < c₀ := by norm_num [c₀]
  have hc2 := c₂_pos
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  set c₁ := 1 + eta2'L1 / (x / v / U) with hc₁
  set c := cPlus x U V with hc
  have hc1 : 1 ≤ c₁ := by
    have : 0 ≤ eta2'L1 / (x / v / U) := by positivity
    linarith
  have hcc : c₁ ≤ c := by
    simp only [hc₁, hc, cPlus]
    have e1 : eta2'L1 / (x / v / U) = eta2'L1 * U * v / x := by field_simp
    have e2 : eta2'L1 / (x / (U * V)) = eta2'L1 * U * V / x := by field_simp
    rw [e1, e2]; gcongr
  have hcpos : 0 ≤ c := by linarith
  set s := ((q / Nat.gcd q v : ℕ) : ℝ) with hs
  have hs0 : 0 < s := by linarith
  unfold bound_4_31
  simp only []
  rw [← hc₁]
  -- The five terms.
  have hsq : √(c₀ * c₁) ≤ √(c₀ * c) := Real.sqrt_le_sqrt (by gcongr)
  have hsq3 : √(3 * c₀ * c₁) ≤ √(3 * c₀ * c) := Real.sqrt_le_sqrt (by gcongr)
  have t1 : 2 * √(c₀ * c₁) / π * U ≤ 2 * √(c₀ * c) / π * U := by gcongr
  have t2 : 3 * c₁ / 2 * (x / v / s) * logPlus (U / (c₂ * (x / v) / s)) ≤
      3 * c / (2 * c₂ * rexp 1) * U := by
    have e : U / (c₂ * (x / v) / s) = (U / c₂) / (x / v / s) := by field_simp
    rw [e]
    have := mul_logPlus_div_le (show 0 < x / v / s by positivity) (show 0 ≤ U / c₂ by positivity)
    calc 3 * c₁ / 2 * (x / v / s) * logPlus (U / c₂ / (x / v / s))
        = 3 * c₁ / 2 * ((x / v / s) * logPlus (U / c₂ / (x / v / s))) := by ring
      _ ≤ 3 * c / 2 * (U / c₂ / rexp 1) := by
          gcongr
          exact mul_nonneg (by positivity) (logPlus_nonneg _)
      _ = 3 * c / (2 * c₂ * rexp 1) * U := by field_simp
  have t3 : √(c₀ * c₁) / π * s * logPlus (U / (s / 2)) ≤
      √(c₀ * c) / π * (logPlus (2 * U / q) + 1 / rexp 1) * q := by
    have e : U / (s / 2) = 2 * U / s := by field_simp
    rw [e]
    have := mul_logPlus_mono hs0 hqvq (show 0 ≤ 2 * U by positivity)
    calc √(c₀ * c₁) / π * s * logPlus (2 * U / s) = √(c₀ * c₁) / π * (s * logPlus (2 * U / s)) := by
          ring
      _ ≤ √(c₀ * c) / π * (q * logPlus (2 * U / q) + q / rexp 1) := by
          gcongr
          exact mul_nonneg hs0.le (logPlus_nonneg _)
      _ = _ := by ring
  have t4 : 2 * eta2'L1 / π * s * max 1 (Real.log (c₀ * rexp 3 * s ^ 2 / (4 * π * eta2'L1 * (x / v))))
      ≤ 2 * eta2'L1 / π * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 * V / (4 * π * eta2'L1 * x))) * q := by
    have harg : c₀ * rexp 3 * s ^ 2 / (4 * π * eta2'L1 * (x / v)) ≤
        c₀ * rexp 3 * q ^ 2 * V / (4 * π * eta2'L1 * x) := by
      rw [show c₀ * rexp 3 * s ^ 2 / (4 * π * eta2'L1 * (x / v)) =
        c₀ * rexp 3 * s ^ 2 * v / (4 * π * eta2'L1 * x) by field_simp]
      gcongr
    have hm : max 1 (Real.log (c₀ * rexp 3 * s ^ 2 / (4 * π * eta2'L1 * (x / v)))) ≤
        max 1 (Real.log (c₀ * rexp 3 * q ^ 2 * V / (4 * π * eta2'L1 * x))) :=
      max_le_max le_rfl (Real.log_le_log (by positivity) harg)
    have : 0 ≤ max 1 (Real.log (c₀ * rexp 3 * s ^ 2 / (4 * π * eta2'L1 * (x / v)))) :=
      zero_le_one.trans (le_max_left _ _)
    calc _ = 2 * eta2'L1 / π * (s * max 1 (Real.log (c₀ * rexp 3 * s ^ 2 /
          (4 * π * eta2'L1 * (x / v))))) := by ring
      _ ≤ 2 * eta2'L1 / π * (q * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 * V /
          (4 * π * eta2'L1 * x)))) := by gcongr
      _ = _ := by ring
  have t5 : (2 * √(3 * c₀ * c₁) / π + 3 * c₁ / (2 * c₂) + 55 * c₀ * c₂ / (6 * π ^ 2)) * s ≤
      (2 * √(3 * c₀ * c) / π + 3 * c / (2 * c₂) + 55 * c₀ * c₂ / (6 * π ^ 2)) * q := by
    gcongr
  unfold coefUV coefQ
  nlinarith [t1, t2, t3, t4, t5]

theorem muBound_nonneg (U : ℝ) {q : ℕ} (hq : 1 ≤ q) : 0 ≤ muBound U q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold muBound
  split_ifs with h
  · refine le_min zero_le_one (div_nonneg (by positivity) (Real.log_nonneg ?_))
    rw [le_div_iff₀ (by positivity)]
    linarith
  · exact zero_le_one

theorem coefUV_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ coefUV c := by
  unfold coefUV
  have := c₂_pos; have := Real.pi_pos
  positivity

theorem coefQ_nonneg (x : ℝ) (q : ℕ) (U V : ℝ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ coefQ x q U V c := by
  unfold coefQ
  have := c₂_pos; have := Real.pi_pos; have := eta2'L1_pos
  have h1 : 0 ≤ max 1 (Real.log (c₀ * rexp 3 * q ^ 2 * V / (4 * π * eta2'L1 * x))) :=
    zero_le_one.trans (le_max_left _ _)
  have h2 := logPlus_nonneg (2 * U / q)
  have : (0 : ℝ) < c₀ := by norm_num [c₀]
  positivity

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius] in
/-- **[H, (6.12) + (6.13)]**, our version, for `|δ| ≤ 1/2c₂` and `qV ≤ Q`:
`|S_{I,2}| ≤ (x/2q) min(1, c₀/(πδ)²) μ log(Vq)`
`+ (c₀(1/8 - 1/2π²)/x) ((U²/q)(0.5004V² + Vq log q) + 0.5004 (2U + q) V²)`
`+ 1.0004 (2√(c₀c₊)/π + 3c₊/2ec₂) UV + 1.0004 C_Q Q`,
with `μ = min(1, (4/5)(2q/φ(2q))/log(M₀/2q²))` (`muBound`), `M₀ = min(Q/2V, U)`,
`c₊ = 1 + 8 log 2/(x/UV)` and `C_Q = coefQ`.  Compared with [H], the term `U²V log V`
is replaced by `U²V log q`, and `√(c₀c₊)/π · Q log(U/(q/2))` becomes
`√(c₀c₊)/π · Q (log⁺(2U/q) + 1/e)` (no assumption `Q ≤ 2UV/e`). [H, (2.14), (2.17)] enter as
`1.0004 V` and `0.5004 V²` (`Prelim.sum_vonMangoldt_le_a14`, `Prelim.sum_vonMangoldt_mul_lt_a17`). -/
theorem typeI2_le_small {α x δ Q U V : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q) (hx : 0 < x)
    (hqV : q * V ≤ Q) (hQV : 16 * V ≤ Q) (hU : 1 ≤ U) (hV : 2.5e7 ≤ V) (hUV : U * V ≤ x)
    (hδ : |δ| ≤ 1 / (2 * c₂)) :
    ‖typeI2 α x U V‖ ≤
      x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q * Real.log (V * q) +
        c₀ * (1 / 8 - 1 / (2 * π ^ 2)) / x *
          (U ^ 2 / q * (0.5004 * V ^ 2 + V * q * Real.log q) + (2 * U + q) * (0.5004 * V ^ 2)) +
        1.0004 * coefUV (cPlus x U V) * (U * V) + 1.0004 * coefQ x q U V (cPlus x U V) * Q := by
  have hsum := (typeI2_le_sum h hx hqV hQV hU (by linarith) hUV).1 hδ
  refine hsum.trans ?_
  obtain ⟨hq, -, -, hδQ', -⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hV0 : 0 < V := by linarith
  have hQ : 0 < Q := by linarith
  have hU0 : 0 < U := by linarith
  have hδQ : |δ| * q * Q ≤ x := by
    rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity), one_mul] at hδQ'
    linarith
  set N := ⌊V⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNV : (N : ℝ) ≤ V := Nat.floor_le hV0.le
  set A := x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q with hA
  set K := c₀ * (1 / 8 - 1 / (2 * π ^ 2)) / x with hK
  set c := cPlus x U V with hc
  set C := coefUV c * U + coefQ x q U V c * q with hC
  have hc0 : 0 ≤ c := by
    simp only [hc, cPlus]; have := eta2'L1_pos; positivity
  have hmi : 0 ≤ minInv c₀ (π * δ) := by
    unfold minInv; split_ifs
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by norm_num [c₀]) (sq_nonneg _))
  have hA0 : 0 ≤ A := by
    have := muBound_nonneg (min (Q / (2 * V)) U) hq; positivity
  have hK0 : 0 ≤ K := by
    have := Real.pi_gt_three; have := Real.pi_pos
    have : 0 ≤ 1 / 8 - 1 / (2 * π ^ 2) := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have : (0 : ℝ) < c₀ := by norm_num [c₀]
    positivity
  have hC0 : 0 ≤ C := by
    have := coefUV_nonneg hc0; have := coefQ_nonneg x q U V hc0; positivity
  -- Per-`v` bound.
  set F : ℕ → ℝ := fun v => A * (1 / v * Nat.gcd q v) +
    K * (U ^ 2 / q * (v * Nat.gcd q v) + (2 * U + q) * v) + C with hF
  have hF0 : ∀ v, 0 ≤ F v := fun v => by simp only [hF]; positivity
  have step1 : (∑ v ∈ Icc 1 N, if Odd v then (Λ v : ℝ) * (bound_4_30 (x / v) δ (q / Nat.gcd q v) U +
      bound_4_31 (x / v) (q / Nat.gcd q v) U) else 0) ≤ ∑ v ∈ Icc 1 N, (Λ v : ℝ) * F v := by
    refine sum_le_sum fun v hv => ?_
    have hv1 := (mem_Icc.1 hv).1
    have hvV : (v : ℝ) ≤ V := (Nat.cast_le.2 (mem_Icc.1 hv).2).trans hNV
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := v)
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ hΛ
      have h30 := bound_4_30_v_le (δ := δ) hq hx hδQ hU0 hQ hv1 hvV
      have h31 := bound_4_31_v_le hq hx hU0 hv1 hvV (V := V)
      simp only [hF, hA, hK, hC, hc]
      have : x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q *
          (Nat.gcd q v / v) = x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q *
          (1 / v * Nat.gcd q v) := by ring
      have : U ^ 2 / q * v * Nat.gcd q v = U ^ 2 / q * (v * Nat.gcd q v) := by ring
      linarith
    · exact mul_nonneg hΛ (hF0 v)
  have e : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * F v =
      A * ∑ v ∈ Icc 1 N, (Λ v : ℝ) * (1 / v) * Nat.gcd q v +
        K * U ^ 2 / q * ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v * Nat.gcd q v +
        K * (2 * U + q) * ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v + C * ∑ v ∈ Icc 1 N, (Λ v : ℝ) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [hF]; ring
  rw [e] at step1
  refine step1.trans ?_
  -- The sums over `v`.
  have s1 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * (1 / v) * Nat.gcd q v ≤ Real.log (V * q) := by
    refine (sum_vonMangoldt_gcd_div_le hq hN1).trans ?_
    rw [Real.log_mul hV0.ne' hq0.ne']
    have : Real.log N ≤ Real.log V :=
      Real.log_le_log (by exact_mod_cast hN1) hNV
    linarith
  have s3 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v ≤ 0.5004 * V ^ 2 := by
    have := Prelim.sum_vonMangoldt_mul_lt_a17 (y := V) (by norm_num; linarith)
    rw [← hN] at this; linarith [sq_nonneg V]
  have s2 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v * Nat.gcd q v ≤ 0.5004 * V ^ 2 + V * q * Real.log q := by
    refine (sum_vonMangoldt_mul_gcd_le hq (N := N)).trans ?_
    have : (N : ℝ) * q * Real.log q ≤ V * q * Real.log q := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
      gcongr
    linarith
  have s4 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) ≤ 1.0004 * V := by
    have := Prelim.sum_vonMangoldt_le_a14 (y := V) (by linarith)
    rw [← hN] at this; linarith
  have hKU : 0 ≤ K * U ^ 2 / q := by positivity
  have hK2 : 0 ≤ K * (2 * U + q) := by positivity
  have b1 := mul_le_mul_of_nonneg_left s1 hA0
  have b2 := mul_le_mul_of_nonneg_left s2 hKU
  have b3 := mul_le_mul_of_nonneg_left s3 hK2
  have b4 := mul_le_mul_of_nonneg_left s4 hC0
  have hQq : coefQ x q U V c * q * V ≤ coefQ x q U V c * Q := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hqV (coefQ_nonneg x q U V hc0)
  have hlast : C * (1.0004 * V) ≤ 1.0004 * coefUV c * (U * V) + 1.0004 * coefQ x q U V c * Q := by
    simp only [hC]; nlinarith
  have hfin : K * U ^ 2 / q * (0.5004 * V ^ 2 + V * q * Real.log q) +
      K * (2 * U + q) * (0.5004 * V ^ 2) = K * (U ^ 2 / q * (0.5004 * V ^ 2 + V * q * Real.log q) +
        (2 * U + q) * (0.5004 * V ^ 2)) := by ring
  linarith

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/G2Moebius.lean ====

/-!
# `g₂` via Möbius inversion of the coprimality condition ([H, (5.20)])

With `f(r) = μ(r)/σ(r)` for odd `r` (`0` for even `r`) and `S_d(M) = ∑_{r ≤ M, (r, d) = 1} f(r)`:

`g₂(x) = ∑_{d ≤ x} μ(d) f(d)² S_d(⌊x⌋/d)²` (`g2_eq_sum_moebius`).
-/

open Real Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs

/-- `f(r) = μ(r)/σ(r)` for odd `r`, `0` for even `r`. -/
noncomputable def fo (r : ℕ) : ℝ := if Odd r then (μ r : ℝ) / (σ 1 r : ℝ) else 0

/-- `S_d(M) = ∑_{r ≤ M, (r, d) = 1} f(r)`. -/
noncomputable def Sd (d M : ℕ) : ℝ := ∑ r ∈ Icc 1 M, if Nat.Coprime r d then fo r else 0

theorem g2_sum_moebius_divisors (n : ℕ) : ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have : ((∑ d ∈ n.divisors, μ d : ℤ) : ℝ) = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at this; rw [this]

/-- The summand of `g₂` in terms of `f`. -/
theorem g2_term_eq (r₁ r₂ : ℕ) :
    (if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then (μ r₁ : ℝ) * μ r₂ / ((σ 1 r₁ : ℝ) * σ 1 r₂) else 0) =
      if Nat.Coprime r₁ r₂ then fo r₁ * fo r₂ else 0 := by
  unfold fo
  by_cases hc : Nat.Coprime r₁ r₂
  · by_cases h₁ : Odd r₁ <;> by_cases h₂ : Odd r₂ <;>
      simp [h₁, h₂, Nat.odd_mul, div_mul_div_comm]
  · simp [hc]

/-- **`g₂(x) = ∑_{d ≤ N} μ(d) (∑_{r ≤ N, d ∣ r} f(r))²`**, `N = ⌊x⌋`. -/
theorem g2_eq_sum_dvd (x : ℝ) :
    g2 x = ∑ d ∈ Icc 1 ⌊x⌋₊, (μ d : ℝ) * (∑ r ∈ (Icc 1 ⌊x⌋₊).filter (d ∣ ·), fo r) ^ 2 := by
  set N := ⌊x⌋₊
  unfold g2
  simp_rw [g2_term_eq]
  -- `[coprime] = ∑_{d ∣ gcd} μ(d)`
  have hcop : ∀ r₁ r₂ : ℕ, (if Nat.Coprime r₁ r₂ then fo r₁ * fo r₂ else 0) =
      ∑ d ∈ (Nat.gcd r₁ r₂).divisors, (μ d : ℝ) * (fo r₁ * fo r₂) := by
    intro r₁ r₂
    rw [← sum_mul, g2_sum_moebius_divisors]
    simp only [Nat.Coprime]; split_ifs <;> simp
  simp_rw [hcop]
  -- swap: `∑_{r₁, r₂} ∑_{d ∣ (r₁, r₂)} = ∑_d ∑_{d ∣ r₁} ∑_{d ∣ r₂}`
  have hswap : ∀ r₁ ∈ Icc 1 N, ∀ r₂ ∈ Icc 1 N,
      ∑ d ∈ (Nat.gcd r₁ r₂).divisors, (μ d : ℝ) * (fo r₁ * fo r₂) =
        ∑ d ∈ Icc 1 N, if d ∣ r₁ ∧ d ∣ r₂ then (μ d : ℝ) * (fo r₁ * fo r₂) else 0 := by
    intro r₁ hr₁ r₂ hr₂
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
    have h1 := (mem_Icc.1 hr₁).1; have h2 := (mem_Icc.1 hr₁).2
    constructor
    · rintro ⟨⟨hd1, hd2⟩, hg⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd1 (by omega)
      exact ⟨⟨hpos, (Nat.le_of_dvd (by omega) hd1).trans h2⟩, hd1, hd2⟩
    · rintro ⟨-, hd1, hd2⟩
      exact ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_left _ (by omega)).ne'⟩
  rw [sum_congr rfl fun r₁ hr₁ => sum_congr rfl fun r₂ hr₂ => hswap r₁ hr₁ r₂ hr₂]
  have hin : ∀ r₁ ∈ Icc 1 N, (∑ r₂ ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
      if d ∣ r₁ ∧ d ∣ r₂ then (μ d : ℝ) * (fo r₁ * fo r₂) else 0) =
      ∑ d ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, if d ∣ r₁ ∧ d ∣ r₂ then (μ d : ℝ) * (fo r₁ * fo r₂) else 0 :=
    fun _ _ => sum_comm
  rw [sum_congr rfl hin, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter, sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r₂ _ => ?_
  by_cases h1 : d ∣ r₁ <;> by_cases h2 : d ∣ r₂ <;> simp [h1, h2]

theorem fo_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : fo (a * b) = fo a * fo b := by
  unfold fo
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [ha, hb, Nat.odd_mul]
  rw [div_mul_div_comm]

theorem fo_mul_eq_zero {d r : ℕ} (h : ¬Nat.Coprime d r) : fo (d * r) = 0 := by
  unfold fo
  have : μ (d * r) = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs =>
    h (Nat.squarefree_mul_iff.1 hs).1
  simp [this]

/-- `∑_{r ≤ N, d ∣ r} f(r) = f(d) S_d(N/d)` for squarefree `d`. -/
theorem sum_dvd_fo {d N : ℕ} (hd0 : 1 ≤ d) :
    ∑ r ∈ (Icc 1 N).filter (d ∣ ·), fo r = fo d * Sd d (N / d) := by
  have himg : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
    ext r
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; simp at h1
        · exact hk
      · rw [Nat.le_div_iff_mul_le hd0]; rw [mul_comm]; exact h2
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩, dvd_mul_right d k⟩
      rw [Nat.le_div_iff_mul_le hd0] at hk2; rw [mul_comm]; exact hk2
  rw [himg, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd0 h), Sd, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  by_cases hc : Nat.Coprime r d
  · rw [if_pos hc, fo_mul_of_coprime hc.symm]
  · rw [if_neg hc, mul_zero, fo_mul_eq_zero (fun h => hc h.symm)]

/-- **[H, (5.20)]**: `g₂(x) = ∑_{d ≤ N} μ(d) f(d)² S_d(N/d)²`, `N = ⌊x⌋`. -/
theorem g2_eq_sum_moebius (x : ℝ) :
    g2 x = ∑ d ∈ Icc 1 ⌊x⌋₊, (μ d : ℝ) * fo d ^ 2 * Sd d (⌊x⌋₊ / d) ^ 2 := by
  rw [g2_eq_sum_dvd]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_dvd_fo (mem_Icc.1 hd).1]; ring

/-- `|g₂(x)| ≤ ∑_{d ≤ N} f(d)² S_d(N/d)²`. -/
theorem abs_g2_le_sum (x : ℝ) :
    |g2 x| ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, fo d ^ 2 * Sd d (⌊x⌋₊ / d) ^ 2 := by
  rw [g2_eq_sum_moebius]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (fo d)),
    abs_of_nonneg (sq_nonneg (Sd d (⌊x⌋₊ / d))), mul_assoc]
  have : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc |(μ d : ℝ)| * (fo d ^ 2 * Sd d (⌊x⌋₊ / d) ^ 2) ≤ 1 * (fo d ^ 2 * Sd d (⌊x⌋₊ / d) ^ 2) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := one_mul _

/-! ### `f·1_{(·,d)=1} = H_d ∗ (μ/id)` with `H_d = f·1_{(·,d)=1} ∗ (1/id) ≥ 0` -/

section Conv
open ArithmeticFunction

/-- `F_d(n) = f(n)` for `(n, d) = 1`, `0` otherwise. -/
noncomputable def Fd (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Nat.Coprime n d then fo n else 0, by simp [fo]⟩

/-- `n ↦ 1/n`. -/
noncomputable def Rc : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

/-- `n ↦ μ(n)/n`. -/
noncomputable def Mu : ArithmeticFunction ℝ := ⟨fun n => (μ n : ℝ) / n, by simp⟩

/-- `H_d = F_d ∗ (1/id)`. -/
noncomputable def Hd (d : ℕ) : ArithmeticFunction ℝ := Fd d * Rc

theorem Fd_apply (d n : ℕ) : Fd d n = if Nat.Coprime n d then fo n else 0 := rfl
theorem Rc_apply (n : ℕ) : Rc n = (n : ℝ)⁻¹ := rfl
theorem Mu_apply (n : ℕ) : Mu n = (μ n : ℝ) / n := rfl

theorem Rc_mul_Mu : Rc * Mu = 1 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [mul_apply, one_apply]
  have h1 : ∀ x ∈ n.divisorsAntidiagonal, Rc x.1 * Mu x.2 = (μ x.2 : ℝ) / n := by
    intro x hx
    have hx' := Nat.mem_divisorsAntidiagonal.1 hx
    have h1 : (x.1 : ℝ) ≠ 0 := by
      have := hx'.1; intro h; apply hx'.2; rw [← this]; simp [Nat.cast_eq_zero.1 h]
    have h2 : (x.2 : ℝ) ≠ 0 := by
      have := hx'.1; intro h; apply hx'.2; rw [← this]; simp [Nat.cast_eq_zero.1 h]
    rw [Rc_apply, Mu_apply, ← hx'.1]; push_cast; field_simp
  rw [sum_congr rfl h1, ← sum_div]
  have h2 := Nat.sum_divisorsAntidiagonal' (fun _ b => (μ b : ℝ)) (n := n)
  rw [h2, g2_sum_moebius_divisors]
  split_ifs with h
  · subst h; simp
  · simp

theorem Hd_mul_Mu (d : ℕ) : Hd d * Mu = Fd d := by
  rw [Hd, mul_assoc, Rc_mul_Mu, mul_one]

/-- **`S_d(M) = ∑_{a ≤ M} H_d(a) m(M/a)`**, `m(K) = ∑_{b ≤ K} μ(b)/b`. -/
theorem Sd_eq (d M : ℕ) :
    Sd d M = ∑ a ∈ Icc 1 M, Hd d a * ∑ b ∈ Icc 1 (M / a), (μ b : ℝ) / b := by
  have h := sum_Ioc_mul_eq_sum_sum (Hd d) Mu M
  rw [Hd_mul_Mu] at h
  exact h

theorem fo_one : fo 1 = 1 := by simp [fo]

theorem fo_prime {p : ℕ} (hp : p.Prime) : fo p = if p = 2 then 0 else -1 / ((p : ℝ) + 1) := by
  unfold fo
  rcases hp.eq_two_or_odd' with rfl | hodd
  · simp
  · have h2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
    have hs : (σ 1 p : ℝ) = p + 1 := by
      have := sigma_one_apply_prime_pow (i := 1) hp
      simp only [pow_one] at this; rw [this]; simp [sum_range_succ]; ring
    rw [if_pos hodd, if_neg h2, moebius_apply_prime hp, hs]; push_cast; ring

theorem fo_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : fo (p ^ k) = 0 := by
  unfold fo
  simp [moebius_apply_prime_pow hp (by omega : k ≠ 0), show k ≠ 1 by omega]

theorem isMultiplicative_Fd (d : ℕ) : IsMultiplicative (Fd d) := by
  refine ⟨by simp [Fd_apply, fo_one], fun {m n} hmn => ?_⟩
  simp only [Fd_apply, Nat.coprime_mul_iff_left]
  by_cases hm : Nat.Coprime m d
  · by_cases hn : Nat.Coprime n d
    · rw [if_pos ⟨hm, hn⟩, if_pos hm, if_pos hn, fo_mul_of_coprime hmn]
    · rw [if_neg fun h => hn h.2, if_neg hn, mul_zero]
  · rw [if_neg fun h => hm h.1, if_neg hm, zero_mul]

theorem isMultiplicative_Rc : IsMultiplicative Rc :=
  ⟨by simp [Rc_apply], fun {m n} _ => by simp only [Rc_apply, Nat.cast_mul, mul_inv]⟩

theorem isMultiplicative_Hd (d : ℕ) : IsMultiplicative (Hd d) :=
  (isMultiplicative_Fd d).mul isMultiplicative_Rc

/-- `κ_p = 1/(p+1)` for odd `p ∤ d`, `1` otherwise. -/
noncomputable def kapH (d p : ℕ) : ℝ := if p ≠ 2 ∧ ¬ p ∣ d then 1 / (p + 1) else 1

theorem kapH_nonneg (d p : ℕ) : 0 ≤ kapH d p := by unfold kapH; split_ifs <;> positivity

theorem Hd_prime_pow {d p : ℕ} (hp : p.Prime) (k : ℕ) :
    Hd d (p ^ (k + 1)) = kapH d p * ((p : ℝ)⁻¹) ^ (k + 1) := by
  rw [Hd, TernaryGoldbach.Prelim.conv_pp _ _ hp, sum_range_succ', sum_range_succ']
  have h0 : ∑ i ∈ range k, Fd d (p ^ (i + 1 + 1)) * Rc (p ^ (k + 1 - (i + 1 + 1))) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [Fd_apply, fo_prime_pow hp (by omega)]; simp
  rw [h0, zero_add, pow_zero, (isMultiplicative_Fd d).map_one, one_mul, pow_one,
    show k + 1 - (0 + 1) = k by omega, show k + 1 - 0 = k + 1 by omega, Rc_apply, Rc_apply, Fd_apply]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcop : Nat.Coprime p d ↔ ¬ p ∣ d := hp.coprime_iff_not_dvd
  unfold kapH
  by_cases h2 : p = 2
  · subst h2
    simp [fo_prime hp]
  · rw [fo_prime hp, if_neg h2]
    by_cases hd : p ∣ d
    · simp [hcop, hd, h2]
    · rw [if_pos (hcop.2 hd), if_pos ⟨h2, hd⟩, inv_pow]
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

theorem Hd_nonneg (d n : ℕ) : 0 ≤ Hd d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [IsMultiplicative.multiplicative_factorization (Hd d) (isMultiplicative_Hd d) hn]
  unfold Finsupp.prod
  refine prod_nonneg fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hp)
  show 0 ≤ Hd d (p ^ n.factorization p)
  rw [hk, Hd_prime_pow hp']
  exact mul_nonneg (kapH_nonneg d p) (by positivity)

end Conv

/-! ### Euler products -/

/-- `∑_{n ≤ A} f(n) ≤ ∏_{p ≤ A} ∑_e f(p^e)` for nonnegative multiplicative `f`. -/
theorem sum_le_euler {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (h1 : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖f (p ^ e)‖)) (A : ℕ) :
    ∑ n ∈ Icc 1 A, f n ≤ ∏ p ∈ Nat.primesBelow (A + 1), ∑' e, f (p ^ e) := by
  obtain ⟨-, hHas⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum h1 hmul hsum (A + 1)
  have hsub : ∑ n ∈ Icc 1 A, f n = ∑ x ∈ (Icc 1 A).subtype (· ∈ (A + 1).smoothNumbers), f x := by
    rw [sum_subtype_eq_sum_filter, filter_true_of_mem]
    intro n hn
    rw [Nat.mem_smoothNumbers]
    refine ⟨by have := (mem_Icc.1 hn).1; omega, fun p hp => ?_⟩
    have := Nat.le_of_mem_primeFactorsList hp; have := (mem_Icc.1 hn).2; omega
  rw [hsub]
  exact sum_le_hasSum (f := fun m : (A + 1).smoothNumbers => f m) _ (fun x _ => hf0 x) hHas

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeI2Large.lean ====

variable [Fact TernaryGoldbach.PlattGRH]

/-!
# Type I totals [H, §6.2.2]: the case `|δ| ≥ 1/2c₂` ((6.8), (6.14))
-/

open Real Finset
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MinorArcs

/-- [H, p. 106]: `∑_{v ≤ V} Λ(v) min(⌊x/v/|δ|q_v⌋ + 1, 2U)`
`≤ (x/|δ|q)(1.03883 + log q + log⁺(6UV|δ|q/√2x)) + 1.0004 V`, from `ψ(y) < 1.03883 y`
(`Prelim.sum_vonMangoldt_lt`) and [H, (2.14)] `ψ(V) ≤ 1.0004 V` (`Prelim.sum_vonMangoldt_le_a14`). -/
theorem sum_min_floor_le {x δ U V : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) (hδ : 0 < |δ|)
    (hU : 0 < U) (hV : 2.5e7 ≤ V) :
    ∑ v ∈ Icc 1 ⌊V⌋₊, (Λ v : ℝ) *
        min ((⌊x / v / (|δ| * ((q / Nat.gcd q v : ℕ) : ℝ))⌋₊ : ℝ) + 1) (2 * U) ≤
      x / (|δ| * q) * (1.03883 + Real.log q + logPlus (6 * U * V * |δ| * q / (√2 * x))) +
        1.0004 * V := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hV0 : 0 < V := by linarith
  set N := ⌊V⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNV : (N : ℝ) ≤ V := Nat.floor_le hV0.le
  set v₀ := x / (2 * U * |δ| * q) with hv₀
  have hv₀0 : 0 < v₀ := by positivity
  set M := ⌊v₀⌋₊ with hM
  set B := x / (|δ| * q) with hB
  have hB0 : 0 < B := by positivity
  have hΛ : ∀ v, (0 : ℝ) ≤ Λ v := fun v => ArithmeticFunction.vonMangoldt_nonneg
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun v => v ≤ M)]
  -- Small `v`: the minimum is at most `2U`.
  have p1 : ∑ v ∈ (Icc 1 N).filter (fun v => v ≤ M), (Λ v : ℝ) *
      min ((⌊x / v / (|δ| * ((q / Nat.gcd q v : ℕ) : ℝ))⌋₊ : ℝ) + 1) (2 * U) ≤ 1.03883 * B := by
    calc _ ≤ ∑ v ∈ Icc 1 M, (Λ v : ℝ) * (2 * U) := by
          refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hΛ v)).trans
            (sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => mul_nonneg (hΛ v) (by positivity))
          intro v hv; simp only [mem_filter, mem_Icc] at hv ⊢; omega
      _ = 2 * U * ∑ v ∈ Icc 1 M, (Λ v : ℝ) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * U * (1.03883 * v₀) :=
          mul_le_mul_of_nonneg_left (Prelim.sum_vonMangoldt_lt hv₀0).le (by positivity)
      _ = 1.03883 * B := by simp only [hv₀, hB]; field_simp
  -- Large `v`: the minimum is at most `x(q,v)/(v|δ|q) + 1`.
  set S := (Icc 1 N).filter (fun v => ¬v ≤ M) with hS
  have hSsub : S ⊆ Icc 1 N := filter_subset _ _
  have p2a : ∑ v ∈ S, (Λ v : ℝ) *
      min ((⌊x / v / (|δ| * ((q / Nat.gcd q v : ℕ) : ℝ))⌋₊ : ℝ) + 1) (2 * U) ≤
      B * ∑ v ∈ S, (Λ v : ℝ) * (1 / v) * Nat.gcd q v + ∑ v ∈ S, (Λ v : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have hv1 : 1 ≤ v := (mem_Icc.1 (hSsub hv)).1
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hv1
    have hg : (0 : ℝ) < Nat.gcd q v := by exact_mod_cast Nat.gcd_pos_of_pos_left v hq
    have hy : x / v / (|δ| * ((q / Nat.gcd q v : ℕ) : ℝ)) = B * (1 / v * Nat.gcd q v) := by
      rw [cast_div_gcd q v hq, hB]; field_simp
    have h1 : min ((⌊x / v / (|δ| * ((q / Nat.gcd q v : ℕ) : ℝ))⌋₊ : ℝ) + 1) (2 * U) ≤
        B * (1 / v * Nat.gcd q v) + 1 := by
      refine (min_le_left _ _).trans ?_
      rw [hy]
      have := Nat.floor_le (show 0 ≤ B * (1 / v * Nat.gcd q v) by positivity)
      linarith
    calc (Λ v : ℝ) * min _ _ ≤ (Λ v : ℝ) * (B * (1 / v * Nat.gcd q v) + 1) :=
          mul_le_mul_of_nonneg_left h1 (hΛ v)
      _ = _ := by ring
  have p2b := sum_vonMangoldt_gcd_div_subset_le hq hSsub
  have p2c : ∑ v ∈ S, (Λ v : ℝ) ≤ 1.0004 * V := by
    refine (sum_le_sum_of_subset_of_nonneg hSsub fun v _ _ => hΛ v).trans ?_
    have := Prelim.sum_vonMangoldt_le_a14 (y := V) (by linarith)
    rw [← hN] at this; linarith
  -- `∑_{v ∈ S} Λ(v)/v ≤ log⁺(6UV|δ|q/√2x)`.
  have p2d : ∑ v ∈ S, (Λ v : ℝ) * (1 / v) ≤ logPlus (6 * U * V * |δ| * q / (√2 * x)) := by
    by_cases hMN : M ≤ N
    · have hsplit := sum_filter_add_sum_filter_not (Icc 1 N) (fun v => v ≤ M)
        (fun v => (Λ v : ℝ) * (1 / v))
      have hfilt : (Icc 1 N).filter (fun v => v ≤ M) = Icc 1 M := by
        ext v; simp only [mem_filter, mem_Icc]; omega
      rw [hfilt] at hsplit
      have hall : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * (1 / v) ≤ Real.log V := by
        have := Prelim.sum_vonMangoldt_div_le_log (x := V) (by linarith)
        rw [← hN] at this
        simpa [div_eq_mul_inv] using this
      have hsmall : Real.log v₀ - Real.log (3 / √2) ≤ ∑ v ∈ Icc 1 M, (Λ v : ℝ) * (1 / v) := by
        by_cases hv1 : 1 ≤ v₀
        · have := Prelim.log_sub_le_sum_vonMangoldt_div hv1
          rw [← hM] at this
          simpa [div_eq_mul_inv] using this
        · push Not at hv1
          have h1 : Real.log v₀ < 0 := Real.log_neg hv₀0 hv1
          have h2 : 0 < Real.log (3 / √2) := Real.log_pos (by
            rw [one_lt_div (by positivity)]
            have : √2 < 2 := by
              rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
            linarith)
          have : 0 ≤ ∑ v ∈ Icc 1 M, (Λ v : ℝ) * (1 / v) :=
            sum_nonneg fun v _ => mul_nonneg (hΛ v) (by positivity)
          linarith
      have heq : Real.log V - (Real.log v₀ - Real.log (3 / √2)) =
          Real.log (6 * U * V * |δ| * q / (√2 * x)) := by
        rw [sub_sub_eq_add_sub, ← Real.log_mul hV0.ne' (by positivity),
          ← Real.log_div (by positivity) hv₀0.ne']
        congr 1
        simp only [hv₀]
        field_simp
        ring
      have : ∑ v ∈ S, (Λ v : ℝ) * (1 / v) ≤ Real.log (6 * U * V * |δ| * q / (√2 * x)) := by
        rw [← heq]; linarith
      exact this.trans (le_max_left _ _)
    · have hSe : S = ∅ := by
        ext v; simp only [hS, mem_filter, mem_Icc, notMem_empty, iff_false]; omega
      rw [hSe, sum_empty]; exact logPlus_nonneg _
  have := mul_le_mul_of_nonneg_left (p2b.trans (add_le_add_left p2d _)) hB0.le
  nlinarith

omit [Fact TernaryGoldbach.PlattGRH] in
theorem logPlus_le_logPlus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : logPlus a ≤ logPlus b :=
  max_le_max (Real.log_le_log ha hab) le_rfl

omit [Fact TernaryGoldbach.PlattGRH] in
/-- [H, (6.8)], per `v`: (4.32) for `x/v`, `q_v = q/(q,v)`, `Q/v`, keeping
`m_v = min(⌊x/v/|δ|q_v⌋ + 1, 2U)` (summed in `sum_min_floor_le`). -/
theorem bound_4_32_v_le {x δ Q U V ε : ℝ} {q v : ℕ} (hq : 1 ≤ q) (hx : 0 < x) (hδ : 0 < |δ|)
    (hδQ : |δ| * q * Q ≤ x) (hU : 0 < U) (hQ : 0 < Q) (hv : 1 ≤ v) (hvV : (v : ℝ) ≤ V)
    (hε : 0 < ε) :
    bound_4_32 (x / v) δ (q / Nat.gcd q v) U (Q / v) ε ≤
      2 * √(c₀ * cPlus x U V) / π * (1 + ε) * √(3 + 2 * ε) *
          min ((⌊x / v / (|δ| * ((q / Nat.gcd q v : ℕ) : ℝ))⌋₊ : ℝ) + 1) (2 * U) +
        (2 * √(c₀ * cPlus x U V) / π * (1 + (1 + ε) * (1 + V / Q) / rexp 1) * U +
          3 / 2 * cPlus x U V * (2 + (1 + ε) / ε * logPlus (2 * U * V * |δ| * q / x)) * (x / Q) +
          35 * c₀ * c₂ / (3 * π ^ 2) * q) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hV : 0 < V := lt_of_lt_of_le hv0 hvV
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hg1 : (1 : ℝ) ≤ Nat.gcd q v := by exact_mod_cast Nat.gcd_pos_of_pos_left v hq
  have hqv := cast_div_gcd q v hq
  have hqv1 : (1 : ℝ) ≤ ((q / Nat.gcd q v : ℕ) : ℝ) := by exact_mod_cast one_le_div_gcd q v hq
  have hqvq : ((q / Nat.gcd q v : ℕ) : ℝ) ≤ q := by rw [hqv]; exact div_le_self hq0.le hg1
  have hL := eta2'L1_pos
  have hc0 : (0 : ℝ) < c₀ := by norm_num [c₀]
  have hc2 := c₂_pos
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  set c := cPlus x U V with hc
  have hcc : 1 + eta2'L1 / (x / v / U) ≤ c := by
    simp only [hc, cPlus]
    have e1 : eta2'L1 / (x / v / U) = eta2'L1 * U * v / x := by field_simp
    have e2 : eta2'L1 / (x / (U * V)) = eta2'L1 * U * V / x := by field_simp
    rw [e1, e2]; gcongr
  have hc1 : 1 ≤ 1 + eta2'L1 / (x / v / U) := by
    have : 0 ≤ eta2'L1 / (x / v / U) := by positivity
    linarith
  set s := ((q / Nat.gcd q v : ℕ) : ℝ) with hs
  have hs0 : 0 < s := by linarith
  set y := x / v / (|δ| * s) with hy
  have hy0 : 0 < y := by positivity
  have hyQ : Q / V ≤ y := by
    rw [hy, div_le_div_iff₀ hV (by positivity)]
    calc Q * (|δ| * s) ≤ Q * (|δ| * q) := by gcongr
      _ = |δ| * q * Q := by ring
      _ ≤ x := hδQ
      _ = x / v * v := by field_simp
      _ ≤ x / v * V := by gcongr
  set m := min ((⌊y⌋₊ : ℝ) + 1) (2 * U) with hm
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  have hmy : m ≤ (1 + V / Q) * y := by
    refine (min_le_left _ _).trans ?_
    have h1 := Nat.floor_le hy0.le
    have h2 : 1 ≤ V / Q * y := by
      rw [show V / Q * y = y / (Q / V) by field_simp, le_div_iff₀ (by positivity)]; linarith
    nlinarith
  set Lg := logPlus (2 * U / y) with hLg
  have hLg0 : 0 ≤ Lg := logPlus_nonneg _
  have hyL : y * Lg ≤ 2 * U / rexp 1 := mul_logPlus_div_le hy0 (by positivity)
  have hLL : Lg ≤ logPlus (2 * U * V * |δ| * q / x) := by
    refine logPlus_le_logPlus (by positivity) ?_
    rw [hy, show 2 * U / (x / v / (|δ| * s)) = 2 * U * v * |δ| * s / x by field_simp]
    gcongr
  have hsq : √(c₀ * (1 + eta2'L1 / (x / v / U))) ≤ √(c₀ * c) := Real.sqrt_le_sqrt (by gcongr)
  unfold bound_4_32
  simp only []
  rw [← hs, ← hy, ← hm, ← hLg]
  have hxQ : x / v / (Q / v) = x / Q := by field_simp
  rw [hxQ]
  have hmL : m * (1 / 2 * Lg) ≤ (1 + V / Q) * U / rexp 1 := by
    calc m * (1 / 2 * Lg) ≤ (1 + V / Q) * y * (1 / 2 * Lg) := by gcongr
      _ = (1 + V / Q) / 2 * (y * Lg) := by ring
      _ ≤ (1 + V / Q) / 2 * (2 * U / rexp 1) := by gcongr
      _ = (1 + V / Q) * U / rexp 1 := by ring
  have hA : 0 ≤ 2 * √(c₀ * c) / π := by positivity
  have t1 : 2 * √(c₀ * (1 + eta2'L1 / (x / v / U))) / π *
      (U + (1 + ε) * m * (√(3 + 2 * ε) + 1 / 2 * Lg)) ≤
      2 * √(c₀ * c) / π * (U + (1 + ε) * m * (√(3 + 2 * ε) + 1 / 2 * Lg)) := by
    gcongr
  have t1' : 2 * √(c₀ * c) / π * (U + (1 + ε) * m * (√(3 + 2 * ε) + 1 / 2 * Lg)) ≤
      2 * √(c₀ * c) / π * (1 + ε) * √(3 + 2 * ε) * m +
        2 * √(c₀ * c) / π * (1 + (1 + ε) * (1 + V / Q) / rexp 1) * U := by
    have : (1 + ε) * (m * (1 / 2 * Lg)) ≤ (1 + ε) * ((1 + V / Q) * U / rexp 1) := by gcongr
    have e1 : U + (1 + ε) * m * (√(3 + 2 * ε) + 1 / 2 * Lg) =
        (1 + ε) * √(3 + 2 * ε) * m + U + (1 + ε) * (m * (1 / 2 * Lg)) := by ring
    have e2 : 2 * √(c₀ * c) / π * (1 + ε) * √(3 + 2 * ε) * m +
        2 * √(c₀ * c) / π * (1 + (1 + ε) * (1 + V / Q) / rexp 1) * U =
        2 * √(c₀ * c) / π * ((1 + ε) * √(3 + 2 * ε) * m + U + (1 + ε) * ((1 + V / Q) * U / rexp 1))
        := by ring
    rw [e1, e2]; gcongr
  have t2 : 3 / 2 * (1 + eta2'L1 / (x / v / U)) * (2 + (1 + ε) / ε * Lg) * (x / Q) ≤
      3 / 2 * c * (2 + (1 + ε) / ε * logPlus (2 * U * V * |δ| * q / x)) * (x / Q) := by
    have : 0 ≤ 3 / 2 * c := by linarith
    gcongr
  have t3 : 35 * c₀ * c₂ / (3 * π ^ 2) * s ≤ 35 * c₀ * c₂ / (3 * π ^ 2) * q := by gcongr
  linarith

variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **[H, (6.12) + (6.14)]**, our version, for `|δ| ≥ 1/2c₂`, `qV ≤ Q` and `0 < ε ≤ 1`:
`|S_{I,2}|` is at most the first two lines of `typeI2_le_small` ((6.12)) plus
`1.0004 (2√(c₀c₊)/π)(1 + (1+ε)(1+V/Q)/e) UV`
`+ 1.0004 (3c₊/2)(2 + ((1+ε)/ε) log⁺(2UV|δ|q/x)) xV/Q + 1.0004 (35c₀c₂/3π²) Q`
`+ (2√(c₀c₊)/π)(1+ε)√(3+2ε) ((x/|δ|q)(1.03883 + log q + log⁺(6UV|δ|q/√2x)) + 1.0004 V)`.
Compared with [H]: the `U/e` term carries a factor `1 + V/Q` (since (4.32) has
`log⁺(2D/y)` rather than `log⁺(2D/(⌊y⌋+1))`). [H, (2.14), (2.17)] enter as `1.0004 V` and
`0.5004 V²` (`Prelim.sum_vonMangoldt_le_a14`, `Prelim.sum_vonMangoldt_mul_lt_a17`). -/
theorem typeI2_le_large {α x δ Q U V ε : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q)
    (hx : 0 < x) (hqV : q * V ≤ Q) (hQV : 16 * V ≤ Q) (hU : 1 ≤ U) (hV : 2.5e7 ≤ V)
    (hUV : U * V ≤ x) (hδ : 1 / (2 * c₂) ≤ |δ|) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖typeI2 α x U V‖ ≤
      x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q * Real.log (V * q) +
        c₀ * (1 / 8 - 1 / (2 * π ^ 2)) / x *
          (U ^ 2 / q * (0.5004 * V ^ 2 + V * q * Real.log q) + (2 * U + q) * (0.5004 * V ^ 2)) +
        1.0004 * (2 * √(c₀ * cPlus x U V) / π * (1 + (1 + ε) * (1 + V / Q) / rexp 1)) * (U * V) +
        1.0004 * (3 / 2 * cPlus x U V * (2 + (1 + ε) / ε * logPlus (2 * U * V * |δ| * q / x))) *
          (x * V / Q) +
        1.0004 * (35 * c₀ * c₂ / (3 * π ^ 2)) * Q +
        2 * √(c₀ * cPlus x U V) / π * (1 + ε) * √(3 + 2 * ε) *
          (x / (|δ| * q) * (1.03883 + Real.log q + logPlus (6 * U * V * |δ| * q / (√2 * x))) +
            1.0004 * V) := by
  have hsum := (typeI2_le_sum h hx hqV hQV hU (by linarith) hUV).2 hδ ε hε hε1
  refine hsum.trans ?_
  obtain ⟨hq, -, -, hδQ', -⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hV0 : 0 < V := by linarith
  have hQ : 0 < Q := by linarith
  have hU0 : 0 < U := by linarith
  have hδ0 : 0 < |δ| := lt_of_lt_of_le (by have := c₂_pos; positivity) hδ
  have hδQ : |δ| * q * Q ≤ x := by
    rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity), one_mul] at hδQ'
    linarith
  set N := ⌊V⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNV : (N : ℝ) ≤ V := Nat.floor_le hV0.le
  set A := x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q with hA
  set K := c₀ * (1 / 8 - 1 / (2 * π ^ 2)) / x with hK
  set c := cPlus x U V with hc
  set C := 2 * √(c₀ * c) / π * (1 + (1 + ε) * (1 + V / Q) / rexp 1) * U +
    3 / 2 * c * (2 + (1 + ε) / ε * logPlus (2 * U * V * |δ| * q / x)) * (x / Q) +
    35 * c₀ * c₂ / (3 * π ^ 2) * q with hC
  set D := 2 * √(c₀ * c) / π * (1 + ε) * √(3 + 2 * ε) with hD
  set m : ℕ → ℝ := fun v => min ((⌊x / v / (|δ| * ((q / Nat.gcd q v : ℕ) : ℝ))⌋₊ : ℝ) + 1)
    (2 * U) with hm
  have hc0 : 0 ≤ c := by
    simp only [hc, cPlus]; have := eta2'L1_pos; positivity
  have hpi := Real.pi_pos
  have hc2 := c₂_pos
  have hc00 : (0 : ℝ) < c₀ := by norm_num [c₀]
  have hmi : 0 ≤ minInv c₀ (π * δ) := by
    unfold minInv; split_ifs
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by norm_num [c₀]) (sq_nonneg _))
  have hA0 : 0 ≤ A := by
    have := muBound_nonneg (min (Q / (2 * V)) U) hq; positivity
  have hK0 : 0 ≤ K := by
    have := Real.pi_gt_three
    have : 0 ≤ 1 / 8 - 1 / (2 * π ^ 2) := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    positivity
  have hC0 : 0 ≤ C := by
    have := logPlus_nonneg (2 * U * V * |δ| * q / x)
    have := Real.exp_pos 1
    positivity
  have hD0 : 0 ≤ D := by positivity
  have hm0 : ∀ v, 0 ≤ m v := fun v => le_min (by positivity) (by positivity)
  set F : ℕ → ℝ := fun v => A * (1 / v * Nat.gcd q v) +
    K * (U ^ 2 / q * (v * Nat.gcd q v) + (2 * U + q) * v) + C + D * m v with hF
  have hF0 : ∀ v, 0 ≤ F v := fun v => by
    simp only [hF]; have := hm0 v; positivity
  have step1 : (∑ v ∈ Icc 1 N, if Odd v then (Λ v : ℝ) * (bound_4_30 (x / v) δ (q / Nat.gcd q v) U +
      bound_4_32 (x / v) δ (q / Nat.gcd q v) U (Q / v) ε) else 0) ≤
      ∑ v ∈ Icc 1 N, (Λ v : ℝ) * F v := by
    refine sum_le_sum fun v hv => ?_
    have hv1 := (mem_Icc.1 hv).1
    have hvV : (v : ℝ) ≤ V := (Nat.cast_le.2 (mem_Icc.1 hv).2).trans hNV
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := v)
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ hΛ
      have h30 := bound_4_30_v_le (δ := δ) hq hx hδQ hU0 hQ hv1 hvV
      have h32 := bound_4_32_v_le hq hx hδ0 hδQ hU0 hQ hv1 hvV hε
      simp only [hF, hA, hK, hC, hc, hD, hm]
      have : x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q *
          (Nat.gcd q v / v) = x / (2 * q) * minInv c₀ (π * δ) * muBound (min (Q / (2 * V)) U) q *
          (1 / v * Nat.gcd q v) := by ring
      have : U ^ 2 / q * v * Nat.gcd q v = U ^ 2 / q * (v * Nat.gcd q v) := by ring
      linarith
    · exact mul_nonneg hΛ (hF0 v)
  have e : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * F v =
      A * ∑ v ∈ Icc 1 N, (Λ v : ℝ) * (1 / v) * Nat.gcd q v +
        K * U ^ 2 / q * ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v * Nat.gcd q v +
        K * (2 * U + q) * ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v + C * ∑ v ∈ Icc 1 N, (Λ v : ℝ) +
        D * ∑ v ∈ Icc 1 N, (Λ v : ℝ) * m v := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [hF]; ring
  rw [e] at step1
  refine step1.trans ?_
  have s1 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * (1 / v) * Nat.gcd q v ≤ Real.log (V * q) := by
    refine (sum_vonMangoldt_gcd_div_le hq hN1).trans ?_
    rw [Real.log_mul hV0.ne' hq0.ne']
    have : Real.log N ≤ Real.log V :=
      Real.log_le_log (by exact_mod_cast hN1) hNV
    linarith
  have s3 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v ≤ 0.5004 * V ^ 2 := by
    have := Prelim.sum_vonMangoldt_mul_lt_a17 (y := V) (by norm_num; linarith)
    rw [← hN] at this; linarith [sq_nonneg V]
  have s2 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v * Nat.gcd q v ≤ 0.5004 * V ^ 2 + V * q * Real.log q := by
    refine (sum_vonMangoldt_mul_gcd_le hq (N := N)).trans ?_
    have : (N : ℝ) * q * Real.log q ≤ V * q * Real.log q := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
      gcongr
    linarith
  have s4 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) ≤ 1.0004 * V := by
    have := Prelim.sum_vonMangoldt_le_a14 (y := V) (by linarith)
    rw [← hN] at this; linarith
  have s5 := sum_min_floor_le (δ := δ) hq hx hδ0 hU0 hV (x := x)
  have hKU : 0 ≤ K * U ^ 2 / q := by positivity
  have hK2 : 0 ≤ K * (2 * U + q) := by positivity
  have b1 := mul_le_mul_of_nonneg_left s1 hA0
  have b2 := mul_le_mul_of_nonneg_left s2 hKU
  have b3 := mul_le_mul_of_nonneg_left s3 hK2
  have b4 := mul_le_mul_of_nonneg_left s4 hC0
  have b5 := mul_le_mul_of_nonneg_left s5 hD0
  have hqQ : 35 * c₀ * c₂ / (3 * π ^ 2) * q * V ≤ 35 * c₀ * c₂ / (3 * π ^ 2) * Q := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hqV (by positivity)
  have hlast : C * (1.0004 * V) ≤
      1.0004 * (2 * √(c₀ * c) / π * (1 + (1 + ε) * (1 + V / Q) / rexp 1)) * (U * V) +
      1.0004 * (3 / 2 * c * (2 + (1 + ε) / ε * logPlus (2 * U * V * |δ| * q / x))) * (x * V / Q) +
      1.0004 * (35 * c₀ * c₂ / (3 * π ^ 2)) * Q := by
    have e2 : C * (1.0004 * V) =
        1.0004 * (2 * √(c₀ * c) / π * (1 + (1 + ε) * (1 + V / Q) / rexp 1)) * (U * V) +
        1.0004 * (3 / 2 * c * (2 + (1 + ε) / ε * logPlus (2 * U * V * |δ| * q / x))) *
          (x * V / Q) + 1.0004 * (35 * c₀ * c₂ / (3 * π ^ 2) * q * V) := by
      simp only [hC]; ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left hqQ (by norm_num : (0 : ℝ) ≤ 1.0004)
    linarith
  have hfin : K * U ^ 2 / q * (0.5004 * V ^ 2 + V * q * Real.log q) +
      K * (2 * U + q) * (0.5004 * V ^ 2) = K * (U ^ 2 / q * (0.5004 * V ^ 2 + V * q * Real.log q) +
        (2 * U + q) * (0.5004 * V ^ 2)) := by ring
  linarith

end TernaryGoldbach.MinorArcs


