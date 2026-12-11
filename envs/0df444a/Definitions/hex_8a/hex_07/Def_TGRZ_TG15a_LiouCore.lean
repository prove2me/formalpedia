-- Prove2me | Definitions.hex_8a.hex_07.Def_TGRZ_TG15a_LiouCore
-- name    : TGRZ_TG15a_LiouCore
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:02:30.623763+00:00
-- url     : https://prove2.me/theorems/8a072272-1b3e-5fc2-aa3f-61aaa53a4d56
-- title:
--   Liouville route core: RamareHarm + LogWalk + SmallPsi + Liouville
-- statement:
--   Core slice of Ramare Liouville route with platform-gap shims.

import Definitions.hex_b9.hex_25.Def_TGRZ_TG15_EtaNormBound
import Mathlib
open MeasureTheory
open scoped BigOperators Classical
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

section AuxIte
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

theorem isSquare_iff_even_factorization {n : ℕ} :
    IsSquare n ↔ ∀ (p : ℕ), p.Prime → Even (n.factorization p) := by
  by_cases h0 : n = 0
  · simp [h0]
  constructor
  · intro ⟨m, hmn⟩ p hp
    have hm : m ≠ 0 := mul_self_ne_zero.mp (hmn ▸ h0)
    simp [hmn, Nat.factorization_mul hm hm]
  · refine fun h ↦ ⟨n.factorization.prod fun a b ↦ a ^ (b / 2), ?_⟩
    rw [← pow_two, ← powMonoidHom_apply, map_finsuppProd]
    nth_rw 1 [← Nat.prod_factorization_pow_eq_self h0]
    refine Finsupp.prod_congr fun p hp ↦ ?_
    rw [powMonoidHom_apply, ← pow_mul,
      Nat.div_two_mul_two_of_even (h p (Nat.prime_of_mem_primeFactors hp))]
end AuxIte

section SecRamareHarm

/-!
# Logarithm and harmonic-sum bounds for the proof of Ramaré's (12.12)

* `log(1 + 1/a)` between partial sums of the artanh series (`log_one_add_inv_ge`,
  `log_one_add_inv_le`, `log_one_add_inv_bounds`);
* `1/(2(n+1)) ≤ H_n − log n − γ ≤ 1/(2n)` for `n ≥ 1` (`harm_bounds`).
-/

open Real Finset Filter Topology

namespace TernaryGoldbach.Prelim.RamPf

/-- The artanh series for `log(1 + 1/a)`. -/
theorem hasSum_log {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1))
      (Real.log (1 + a⁻¹)) := Real.hasSum_log_one_add_inv ha

theorem log_term_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) := by positivity

/-- `log(1 + 1/a) ≥ 2/(2a + 1)`. -/
theorem log_one_add_inv_ge {a : ℝ} (ha : 0 < a) : 2 / (2 * a + 1) ≤ Real.log (1 + a⁻¹) := by
  have := le_hasSum (hasSum_log ha) 0 (fun k _ => log_term_nonneg ha k)
  simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
  rw [div_eq_mul_one_div]; exact this

/-- `K` terms of the series and a geometric tail:
`∑_{k<K} t_k ≤ log(1 + 1/a) ≤ ∑_{k<K} t_k + (2/(2K+1)) y^{2K+1}/(1 − y²)`, `y = 1/(2a+1)`. -/
theorem log_one_add_inv_bounds {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤
        Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤ ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
        2 / (2 * K + 1) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := hasSum_log ha
  refine ⟨sum_le_hasSum _ (fun k _ => log_term_nonneg ha k) h, ?_⟩
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' K).2 h
  -- `f (k + K) ≤ (2/(2K+1)) y^{2K+1} (y²)^k`
  have hg : HasSum (fun k : ℕ => 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k)
      (2 / (2 * K + 1) * y ^ (2 * K + 1) / (1 - y ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 / (2 * K + 1) * y ^ (2 * K + 1))
    rwa [← div_eq_mul_inv] at this
  have hle : ∀ k, f (k + K) ≤ 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k := by
    intro k
    simp only [hf]
    have e : y ^ (2 * (↑(k + K) : ℕ) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [show (2 : ℝ) * ((k + K : ℕ) : ℝ) + 1 = 2 * (k + K : ℕ) + 1 from rfl]
    have e2 : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e2]
    have hk : (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) ≤ 2 / (2 * K + 1) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k := by positivity
    calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
        ≤ 2 / (2 * K + 1) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := mul_le_mul_of_nonneg_right hk hp
      _ = _ := by ring
  have hT := hasSum_le hle htail hg
  linarith

/-- `log(1 + 1/a) ≤ 2/(2a+1) + 1/(6a(a+1)(2a+1))`. -/
theorem log_one_add_inv_le {a : ℝ} (ha : 0 < a) :
    Real.log (1 + a⁻¹) ≤ 2 / (2 * a + 1) + 1 / (6 * a * (a + 1) * (2 * a + 1)) := by
  have h := (log_one_add_inv_bounds ha 1).2
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_add, div_one, mul_one,
    pow_one, Nat.cast_one] at h
  refine h.trans (le_of_eq ?_)
  have h1 : (2 * a + 1) ≠ 0 := by positivity
  have h3 : (1 : ℝ) - (1 / (2 * a + 1)) ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
    field_simp; ring
  have h4 : (2 : ℝ) / (2 + 1) * (1 / (2 * a + 1)) ^ (2 + 1) / (4 * a * (a + 1) / (2 * a + 1) ^ 2) =
      1 / (6 * a * (a + 1) * (2 * a + 1)) := by
    have : a + 1 ≠ 0 := by positivity
    rw [show (2 : ℕ) + 1 = 3 from rfl, div_pow, one_pow]
    field_simp; ring
  rw [h3, h4, mul_one_div]

/-! ### `H_n − log n − γ` -/

/-- `d_k = log(k+1) − log k − 1/(k+1)`. -/
theorem dk_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) ≤
        Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1) ∧
      Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1) ≤
        1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.log ((k : ℝ) + 1) - Real.log k = Real.log (1 + (k : ℝ)⁻¹) := by
    rw [← Real.log_div (by positivity) hk0.ne']; congr 1; field_simp
  rw [hlog]
  have hl := log_one_add_inv_ge hk0
  have hu := log_one_add_inv_le hk0
  constructor
  · have : 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) ≤ 2 / (2 * k + 1) - 1 / ((k : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hk0]
    linarith
  · have : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * k * (k + 1) * (2 * k + 1)) - 1 / ((k : ℝ) + 1) ≤
        1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
      have e1 : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * k * (k + 1) * (2 * k + 1)) - 1 / ((k : ℝ) + 1) =
          (6 * k + 1) / (6 * k * (k + 1) * (2 * k + 1)) := by field_simp; ring
      have e2 : 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) = 3 * (2 * k + 1) / (6 * k * (k + 1) * (2 * k + 1)) := by
        field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- `H_n − log n − (H_M − log M) = ∑_{n ≤ k < M} d_k`. -/
theorem harm_diff (n : ℕ) : ∀ M, n ≤ M →
    ((harmonic n : ℚ) : ℝ) - Real.log n - (((harmonic M : ℚ) : ℝ) - Real.log M) =
      ∑ k ∈ Ico n M, (Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hnM ih =>
    rw [sum_Ico_succ_top hnM, ← ih, harmonic_succ]
    push_cast
    ring

theorem harm_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * ((n : ℝ) + 1)) ≤ ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant ∧
      ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant ≤ 1 / (2 * (n : ℝ)) := by
  set u : ℕ → ℝ := fun M => ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniSeq' M with hu
  have hlim : Tendsto u atTop (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant)) :=
    tendsto_const_nhds.sub tendsto_eulerMascheroniSeq'
  have hseq : ∀ M, 1 ≤ M → eulerMascheroniSeq' M = ((harmonic M : ℚ) : ℝ) - Real.log M := by
    intro M hM; rw [eulerMascheroniSeq', ite_eq_right (by omega)]
  -- the telescoped bounds for `M ≥ n`
  have hlow : ∀ M, n ≤ M → 1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((M : ℝ) + 1)) ≤ u M := by
    intro M hM
    simp only [hu]
    rw [hseq M (le_trans hn hM), harm_diff n M hM]
    have hsum : ∑ k ∈ Ico n M, (1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2))) =
        1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((M : ℝ) + 1)) := by
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hnM ih => rw [sum_Ico_succ_top hnM, ih]; push_cast; ring
    rw [← hsum]
    exact sum_le_sum fun k hk => (dk_bounds (le_trans hn (mem_Ico.1 hk).1)).1
  have hup : ∀ M, n ≤ M → u M ≤ 1 / (2 * (n : ℝ)) - 1 / (2 * (M : ℝ)) := by
    intro M hM
    simp only [hu]
    rw [hseq M (le_trans hn hM), harm_diff n M hM]
    have hsum : ∑ k ∈ Ico n M, (1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1))) =
        1 / (2 * (n : ℝ)) - 1 / (2 * (M : ℝ)) := by
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hnM ih => rw [sum_Ico_succ_top hnM, ih]; push_cast; ring
    rw [← hsum]
    exact sum_le_sum fun k hk => (dk_bounds (le_trans hn (mem_Ico.1 hk).1)).2
  have hz1 : Tendsto (fun M : ℕ => 1 / (2 * ((M : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun M => ?_
    field_simp
  have hz2 : Tendsto (fun M : ℕ => 1 / (2 * (M : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun M => ?_
    field_simp
  constructor
  · have h1 : Tendsto (fun M => u M + 1 / (2 * ((M : ℝ) + 1))) atTop
        (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant + 0)) := hlim.add hz1
    rw [add_zero] at h1
    exact ge_of_tendsto h1 (eventually_atTop.2 ⟨n, fun M hM => by linarith [hlow M hM]⟩)
  · have h1 : Tendsto (fun M => u M + 1 / (2 * (M : ℝ))) atTop
        (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant + 0)) := hlim.add hz2
    rw [add_zero] at h1
    exact le_of_tendsto h1 (eventually_atTop.2 ⟨n, fun M hM => by linarith [hup M hM]⟩)

end TernaryGoldbach.Prelim.RamPf

end SecRamareHarm

section SecLogWalk

/-!
# Building blocks for kernel walks over `log n`

* `incrLo n ≤ 10³⁰ log(1 + 1/n) ≤ incrHi n` (`incr_bounds`), from 12 terms of the artanh series
  (`Real.hasSum_log_one_add_inv`) and a geometric tail;
* `isPr`: trial division by `2 ≤ d ≤ 147`, equivalent to primality below `147²` (`isPr_iff`);
* `floor_div_bounds`: `⌊a/b⌋ ≤ a/b ≤ ⌊a/b⌋ + 1`.

Used by `RamareWalk.lean` and `SmallMertensLower.lean`.
-/

open Finset Real

namespace TernaryGoldbach.Prelim.LogWalk

open TernaryGoldbach.Prelim.RamPf (log_one_add_inv_bounds)

/-- `∑_{j<k} ⌊2·10³⁰/((2j+1)(2n+1)^{2j+1})⌋`. -/
def incrAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => incrAux k n + 2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))

def incrLo (n : ℕ) : ℕ := incrAux 12 n
def incrHi (n : ℕ) : ℕ := incrAux 12 n + 12 + 3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) + 1

theorem incrAux_le (n : ℕ) : ∀ k, (incrAux k n : ℝ) ≤
    10 ^ 30 * ∑ j ∈ range k, (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1)
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add]
    refine add_le_add (incrAux_le n k) ?_
    have := Nat.cast_div_le (α := ℝ) (m := 2 * 10 ^ 30) (n := (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))
    refine this.trans (le_of_eq ?_)
    rw [one_div_pow]
    push_cast
    field_simp
    norm_num

theorem le_incrAux (n : ℕ) : ∀ k, 10 ^ 30 * ∑ j ∈ range k,
    (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1) ≤ (incrAux k n : ℝ) + k
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add, Nat.cast_succ]
    have h1 := le_incrAux n k
    have hpos : 0 < (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) := by positivity
    have h2 := Nat.lt_div_mul_add (a := 2 * 10 ^ 30) hpos
    have h3 : ((2 * 10 ^ 30 : ℕ) : ℝ) < ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) *
        (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) + (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hq : (0 : ℝ) < (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
    have h4 : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) ≤
        ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) + 1 := by
      have e : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) =
          ((2 * 10 ^ 30 : ℕ) : ℝ) / (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
        rw [one_div_pow]; push_cast; field_simp; norm_num
      rw [e, div_le_iff₀ hq]; linarith
    linarith

/-- **`incrLo/D ≤ log(1 + 1/n) ≤ incrHi/D`** for `n ≥ 1`. -/
theorem incr_bounds {n : ℕ} (hn : 1 ≤ n) :
    (incrLo n : ℝ) ≤ 10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ∧
      10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ≤ (incrHi n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := log_one_add_inv_bounds hn0 12
  refine ⟨(incrAux_le n 12).trans (by nlinarith), ?_⟩
  have h3 := le_incrAux n 12
  -- the tail `(2/25) y^{25}/(1 − y²) ≤ 3/(25 (2n+1)^{25})`
  set y : ℝ := 1 / (2 * (n : ℝ) + 1) with hy
  have hy0 : 0 < y := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy3 : y ≤ 1 / 3 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htail : 2 / (2 * ((12 : ℕ) : ℝ) + 1) * y ^ (2 * 12 + 1) / (1 - y ^ 2) ≤ 3 / 25 * y ^ 25 := by
    have h1y : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    have : 0 ≤ y ^ 25 := by positivity
    nlinarith
  have hfl : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) ≤ ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) + 1 := by
    have hpos : 0 < 25 * (2 * n + 1) ^ 25 := by positivity
    have h2 := Nat.lt_div_mul_add (a := 3 * 10 ^ 30) hpos
    have hq : (0 : ℝ) < ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast hpos
    have h3' : ((3 * 10 ^ 30 : ℕ) : ℝ) < ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) *
        ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) + ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast h2
    have e : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) = ((3 * 10 ^ 30 : ℕ) : ℝ) / ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by
      rw [hy, one_div_pow]; push_cast; field_simp; norm_num
    rw [e, div_le_iff₀ hq]; linarith
  unfold incrHi
  push_cast
  push_cast at h3
  nlinarith

/-- Trial division by `2 ≤ d ≤ 147` with `d² ≤ p`. -/
def isPr (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 146).all (fun d => p < d * d || p % d != 0)

theorem isPr_iff {p : ℕ} (hp : p < 21609) : isPr p = true ↔ p.Prime := by
  unfold isPr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h.1, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.1 hms
    have hm : m ≤ 147 := by nlinarith
    rcases h.2 m ⟨hm2, by omega⟩ with h1 | h1
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · intro h
    refine ⟨h.two_le, fun d hd => ?_⟩
    by_cases hdd : p < d * d
    · exact Or.inl hdd
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h1
      · omega
      · subst h1; nlinarith

theorem floor_div_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h2 := Nat.lt_div_mul_add (a := a) hb
  have hq : (0 : ℝ) < b := by exact_mod_cast hb
  have : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h2
  rw [div_le_iff₀ hq]; linarith

end TernaryGoldbach.Prelim.LogWalk

end SecLogWalk

section SecSmallPsi

/-!
# Kernel-checked bounds for small arguments

`ψ(n) = log lcm(1, …, n)` (Mathlib, `Chebyshev.psi_eq_log_lcmUpto`), so `ψ(n) < c n` is equivalent to
`lcm(1, …, n) < e^{cn}`. We check `lcm(1, …, n) < e_lo^a · T(f)` with `cn = a + f`, `0 ≤ f < 1`,
`e_lo = 2.7182818283 < e` and `T(f) = ∑_{i<12} f^i/i! ≤ e^f`. The check is a rational inequality
evaluated by the kernel (`decide +kernel`, GMP arithmetic). The lcm is carried along a structurally
recursive loop with `lcm(1, …, n+1) = lcm(lcm(1, …, n), n+1)`. No `native_decide`, so only the three
standard axioms.

The same check with `L = p`, `n = 1` gives upper bounds `log p < c` for single integers.
-/

open Finset

namespace TernaryGoldbach.Prelim.Small

/-- `T(f) = ∑_{i<12} f^i/i!`. -/
def T12 (f : ℚ) : ℚ := ∑ i ∈ range 12, f ^ i / (i.factorial : ℚ)

/-- `e_lo^a` with `e_lo = 2.7182818283`, from natural-number powers. -/
def ELpow (a : ℕ) : ℚ := ((27182818283 ^ a : ℕ) : ℚ) / ((10 ^ (10 * a) : ℕ) : ℚ)

/-- The check `L < e_lo^a · T(f)` where `(cN/cD) n = a + f`. -/
def chkStep (cN cD n L : ℕ) : Bool :=
  decide (((L : ℕ) : ℚ) < ELpow (cN * n / cD) * T12 (((cN * n % cD : ℕ) : ℚ) / cD))

/-- Checks `chkStep` at `n+1, …, n+k`, carrying `L = lcm(1, …, n)`. -/
def loop (cN cD : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, L =>
    chkStep cN cD (n + 1) (Nat.lcm L (n + 1)) && loop cN cD k (n + 1) (Nat.lcm L (n + 1))

theorem lcmUpto_succ (n : ℕ) : Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := by
  have h : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext m; simp only [mem_Icc, mem_insert]; omega
  rw [Nat.lcmUpto, h, Finset.lcm_insert, Nat.lcmUpto]
  simp only [id, lcm_eq_nat_lcm, Nat.lcm_comm]

theorem lcmUpto_zero : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]

theorem loop_spec (cN cD : ℕ) : ∀ k n, loop cN cD k n (Nat.lcmUpto n) = true →
    ∀ m, n < m → m ≤ n + k → chkStep cN cD m (Nat.lcmUpto m) = true := by
  intro k
  induction k with
  | zero => intro n _ m h1 h2; omega
  | succ k ih =>
    intro n h m h1 h2
    rw [loop, Bool.and_eq_true, ← lcmUpto_succ] at h
    rcases (show m = n + 1 ∨ n + 1 < m by omega) with rfl | hm
    · exact h.1
    · exact ih (n + 1) h.2 m hm (by omega)

theorem T12_le_exp {f : ℚ} (hf : 0 ≤ f) : ((T12 f : ℚ) : ℝ) ≤ Real.exp f := by
  have h := Real.sum_le_exp_of_nonneg (x := (f : ℝ)) (by exact_mod_cast hf) 12
  unfold T12; push_cast; exact h

theorem ELpow_le (a : ℕ) : ((ELpow a : ℚ) : ℝ) ≤ Real.exp a := by
  have he := Real.exp_one_gt_d9
  have e : ((ELpow a : ℚ) : ℝ) = (2.7182818283 : ℝ) ^ a := by
    unfold ELpow; push_cast
    rw [pow_mul, ← div_pow]; norm_num
  rw [e, ← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) he.le a

/-- A successful check gives `log L < (cN/cD) n`. -/
theorem log_lt_of_chk {cN cD n L : ℕ} (hD : 0 < cD) (hL : 0 < L)
    (h : chkStep cN cD n L = true) : Real.log L < (cN : ℝ) / cD * n := by
  unfold chkStep at h
  have h' := of_decide_eq_true h
  set a := cN * n / cD
  set r := cN * n % cD
  have hr0 : (0 : ℚ) ≤ ((r : ℕ) : ℚ) / cD := by positivity
  have hq : ((L : ℕ) : ℝ) < ((ELpow a : ℚ) : ℝ) * ((T12 (((r : ℕ) : ℚ) / cD) : ℚ) : ℝ) := by
    exact_mod_cast h'
  have hE : ((ELpow a : ℚ) : ℝ) * ((T12 (((r : ℕ) : ℚ) / cD) : ℚ) : ℝ) ≤
      Real.exp a * Real.exp (((((r : ℕ) : ℚ) / cD : ℚ) : ℝ)) :=
    mul_le_mul (ELpow_le a) (T12_le_exp hr0) (by
      have := T12_le_exp hr0; have := Real.exp_pos (((((r : ℕ) : ℚ) / cD : ℚ) : ℝ))
      unfold T12; positivity) (Real.exp_pos _).le
  have hsum : (a : ℝ) + ((((r : ℕ) : ℚ) / cD : ℚ) : ℝ) = (cN : ℝ) / cD * n := by
    have hdm := Nat.div_add_mod (cN * n) cD
    have hD' : (cD : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have : (cD : ℝ) * a + r = cN * n := by exact_mod_cast hdm
    push_cast
    field_simp
    linarith
  rw [Real.log_lt_iff_lt_exp (by exact_mod_cast hL), ← hsum, Real.exp_add]
  exact hq.trans_le hE

theorem loop_586 : loop 103883 100000 586 0 1 = true := by decide +kernel

/-- `ψ(n) < 1.03883 n` for `1 ≤ n ≤ 586` (kernel-checked; [RS62, Thm 12] in this range). -/
theorem psi_lt_small {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 586) :
    ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) < 1.03883 * n := by
  have hchk := loop_spec 103883 100000 586 0 (by rw [lcmUpto_zero]; exact loop_586) n
    (by omega) (by omega)
  have hlog := log_lt_of_chk (by norm_num) (Nat.lcmUpto_pos n) hchk
  have hψ := Chebyshev.psi_eq_log_lcmUpto n
  have e : Chebyshev.psi n = ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]; rfl
  rw [← e, hψ]
  norm_num at hlog ⊢
  linarith

end TernaryGoldbach.Prelim.Small

end SecSmallPsi

section SecLiouville

/-!
# Liouville identities (Ramaré, Acta Arith. 165 (2014), Lemmas 2.3, 2.5, 3.2)

`λ = sq ∗ μ`, `μ = μ_sq ∗ λ` (`μ_sq(u²) = μ(u)`), and `λ·χ_q = d_q ∗ λ` (`d_q(d) = μ²(d)[d ∣ q]`), all by
multiplicativity; then the partial-sum forms with weights `1/n`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.omega

namespace TernaryGoldbach.Prelim

/-! ### Squares and coprimality -/

theorem isSquare_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  refine ⟨fun hmn => ?_, fun ⟨a, b⟩ => a.mul b⟩
  rw [isSquare_iff_even_factorization] at hmn ⊢
  rw [isSquare_iff_even_factorization]
  have key : ∀ p, p.Prime → m.factorization p = 0 ∨ n.factorization p = 0 := by
    intro p hp
    by_contra! hc
    have h1 : p ∣ m := Nat.dvd_of_factorization_pos hc.1
    have h2 : p ∣ n := Nat.dvd_of_factorization_pos hc.2
    have := Nat.dvd_gcd h1 h2
    rw [h] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  constructor
  · intro p hp
    have e := hmn p hp
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at e
    rcases key p hp with h0 | h0
    · rw [h0]; exact ⟨0, rfl⟩
    · rw [h0, add_zero] at e; exact e
  · intro p hp
    have e := hmn p hp
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at e
    rcases key p hp with h0 | h0
    · rw [h0, zero_add] at e; exact e
    · rw [h0]; exact ⟨0, rfl⟩

theorem isSquare_prime_pow_iff {p k : ℕ} (hp : p.Prime) : IsSquare (p ^ k) ↔ Even k := by
  rw [isSquare_iff_even_factorization, hp.factorization_pow]
  constructor
  · intro h; simpa using h p hp
  · intro h r _
    by_cases hr : r = p
    · subst hr; simpa using h
    · rw [Finsupp.single_eq_of_ne hr]; exact ⟨0, rfl⟩

/-! ### The arithmetic functions -/

/-- `λ` as a real arithmetic function. -/
noncomputable def lam : ArithmeticFunction ℝ := ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

theorem lam_mult : lam.IsMultiplicative := isMultiplicative_liouville.intCast

theorem lam_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : lam (p ^ k) = (-1) ^ k := by
  rw [lam, intCoe_apply, liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  push_cast; ring

/-- Indicator of the nonzero squares. -/
noncomputable def sqI : ArithmeticFunction ℝ :=
  ⟨fun n => by classical exact if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

theorem sqI_apply (n : ℕ) : sqI n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := by
  simp only [sqI, coe_mk]

theorem sqI_mult : sqI.IsMultiplicative := by
  refine ⟨by simp [sqI_apply], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [sqI_apply, hm]
  by_cases hn : n = 0
  · simp [sqI_apply, hn]
  simp only [sqI_apply, ne_eq, mul_eq_zero, hm, hn, or_self, not_false_eq_true, true_and,
    isSquare_mul_of_coprime hmn hm hn]
  split_ifs <;> simp_all

theorem sqI_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : sqI (p ^ k) = if Even k then 1 else 0 := by
  have h0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  simp only [sqI_apply, ne_eq, h0, not_false_eq_true, true_and, isSquare_prime_pow_iff hp]

/-- `μ_sq(u²) = μ(u)`, zero off the squares. -/
noncomputable def msq : ArithmeticFunction ℝ :=
  ⟨fun n => by classical exact if n ≠ 0 ∧ IsSquare n then (μ (Nat.sqrt n) : ℝ) else 0, by simp⟩

theorem msq_apply (n : ℕ) : msq n = if n ≠ 0 ∧ IsSquare n then (μ (Nat.sqrt n) : ℝ) else 0 := by
  simp only [msq, coe_mk]

theorem msq_sq (u : ℕ) (hu : u ≠ 0) : msq (u * u) = μ u := by
  rw [msq_apply, ite_eq_left ⟨mul_ne_zero hu hu, ⟨u, rfl⟩⟩, Nat.sqrt_eq]

theorem msq_mult : msq.IsMultiplicative := by
  refine ⟨by rw [show (1 : ℕ) = 1 * 1 from rfl, msq_sq 1 one_ne_zero]; simp, fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [msq_apply, hm]
  by_cases hn : n = 0
  · simp [msq_apply, hn]
  by_cases hs : IsSquare m ∧ IsSquare n
  · obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hm
    have ht0 : t ≠ 0 := by rintro rfl; simp at hn
    have hst : Nat.Coprime s t :=
      Nat.Coprime.coprime_mul_left (Nat.Coprime.coprime_mul_left_right hmn)
    rw [show s * s * (t * t) = (s * t) * (s * t) by ring, msq_sq _ (mul_ne_zero hs0 ht0),
      msq_sq _ hs0, msq_sq _ ht0, isMultiplicative_moebius.map_mul_of_coprime hst]
    push_cast; ring
  · have hmn' : ¬ IsSquare (m * n) := by rwa [isSquare_mul_of_coprime hmn hm hn]
    rw [msq_apply, ite_eq_right (fun h => hmn' h.2)]
    simp only [not_and_or] at hs
    rcases hs with h | h
    · rw [msq_apply m, ite_eq_right (fun h' => h h'.2), zero_mul]
    · rw [msq_apply n, ite_eq_right (fun h' => h h'.2), mul_zero]

theorem msq_pp_zero {p : ℕ} (_hp : p.Prime) : msq (p ^ 0) = 1 := by
  rw [pow_zero, show (1 : ℕ) = 1 * 1 from rfl, msq_sq 1 one_ne_zero]; simp

theorem msq_pp_one {p : ℕ} (hp : p.Prime) : msq (p ^ 1) = 0 := by
  rw [msq_apply, ite_eq_right]; rintro ⟨-, h⟩
  have := (isSquare_prime_pow_iff hp).1 h
  exact Nat.not_even_one this

theorem msq_pp_two {p : ℕ} (hp : p.Prime) : msq (p ^ 2) = -1 := by
  rw [sq, msq_sq p hp.ne_zero, moebius_apply_prime hp]; simp

theorem msq_pp_ge3 {p : ℕ} (hp : p.Prime) (i : ℕ) : msq (p ^ (i + 3)) = 0 := by
  rw [msq_apply]
  by_cases he : Even (i + 3)
  · obtain ⟨r, hr⟩ := he
    have hpr : p ^ (i + 3) = p ^ r * p ^ r := by rw [hr, pow_add]
    rw [ite_eq_left ⟨pow_ne_zero _ hp.ne_zero, (isSquare_prime_pow_iff hp).2 ⟨r, hr⟩⟩, hpr, Nat.sqrt_eq,
      moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
    simp
  · rw [ite_eq_right]; rintro ⟨-, h⟩; exact he ((isSquare_prime_pow_iff hp).1 h)

/-- `d_q(d) = μ²(d)` for `d ∣ q`, else `0`. -/
noncomputable def dq (q : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => by classical exact if d ≠ 0 ∧ d ∣ q then ((μ d : ℝ)) ^ 2 else 0, by simp⟩

theorem dq_apply (q d : ℕ) : dq q d = if d ≠ 0 ∧ d ∣ q then ((μ d : ℝ)) ^ 2 else 0 := by
  simp only [dq, coe_mk]

theorem dq_mult (q : ℕ) : (dq q).IsMultiplicative := by
  refine ⟨by simp [dq_apply], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [dq_apply, hm]
  by_cases hn : n = 0
  · simp [dq_apply, hn]
  have hiff : m * n ∣ q ↔ m ∣ q ∧ n ∣ q :=
    ⟨fun h => ⟨(Dvd.intro n rfl).trans h, (Dvd.intro_left m rfl).trans h⟩,
      fun ⟨a, b⟩ => hmn.mul_dvd_of_dvd_of_dvd a b⟩
  simp only [dq_apply, ne_eq, mul_eq_zero, hm, hn, or_self, not_false_eq_true, true_and, hiff,
    isMultiplicative_moebius.map_mul_of_coprime hmn]
  split_ifs <;> simp_all; ring

/-! ### Convolutions at prime powers -/

theorem conv_pp (F G : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F * G) (p ^ k) = ∑ i ∈ range (k + 1), F (p ^ i) * G (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b), Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (by have := mem_range.1 hi; omega) hp.pos]

theorem sum_neg_one_pow (k : ℕ) : ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 hk
      rw [ite_eq_left hk, ite_eq_right this, pow_succ, hk.neg_one_pow]; ring
    · have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      rw [ite_eq_right hk, ite_eq_left this, pow_succ, (Nat.not_even_iff_odd.1 hk).neg_one_pow]; ring

/-- `λ ∗ 1 = sq`. -/
theorem lam_mul_zeta : lam * (ζ : ArithmeticFunction ℝ) = sqI := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (lam_mult.mul isMultiplicative_zeta.natCast) _ sqI_mult]
  intro p k hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sqI_pp hp]
  simp only [lam_pp hp]
  exact sum_neg_one_pow k

/-- `λ = sq ∗ μ`. -/
theorem lam_eq_sqI_mul_moebius : lam = sqI * (μ : ArithmeticFunction ℝ) := by
  rw [← lam_mul_zeta, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

/-- `μ = μ_sq ∗ λ`. -/
theorem moebius_eq_msq_mul_lam : (μ : ArithmeticFunction ℝ) = msq * lam := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ isMultiplicative_moebius.intCast _
    (msq_mult.mul lam_mult)]
  intro p k hp
  rw [conv_pp _ _ hp, intCoe_apply]
  have hl1 : lam p = -1 := by simpa using lam_pp hp 1
  rcases k with _ | _ | k
  · simp [msq_mult.map_one, lam_mult.map_one]
  · rw [sum_range_succ, sum_range_succ, sum_range_zero, msq_pp_one hp, msq_pp_zero hp,
      moebius_apply_prime_pow hp (by norm_num)]
    simp [hl1, lam_mult.map_one]
  · rw [sum_range_succ', sum_range_succ', sum_range_succ']
    rw [sum_eq_zero fun i _ => by rw [msq_pp_ge3 hp, zero_mul]]
    rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
    rw [msq_pp_zero hp, msq_pp_one hp, msq_pp_two hp]
    simp only [lam_pp hp]
    have e1 : k + 1 + 1 - (0 + 1 + 1) = k := by omega
    have e2 : k + 1 + 1 - 0 = k + 2 := by omega
    rw [e1, e2, pow_add]; push_cast; ring

/-- `λ·χ_q = d_q ∗ λ`. -/
theorem lam_chiq_eq (q : ℕ) : pmul lam (chiq q) = dq q * lam := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (lam_mult.pmul (chiq_mult q)) _
    ((dq_mult q).mul lam_mult)]
  intro p k hp
  rw [conv_pp _ _ hp, pmul_apply, chiq_apply, lam_pp hp]
  rcases k with _ | k
  · simp [(dq_mult q).map_one, lam_mult.map_one]
  · rw [sum_range_succ', sum_range_succ']
    have h0 : ∀ i ∈ range k, dq q (p ^ (i + 1 + 1)) * lam (p ^ (k + 1 - (i + 1 + 1))) = 0 := by
      intro i _
      have hm : (μ (p ^ (i + 1 + 1)) : ℝ) = 0 := by
        rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]; simp
      rw [dq_apply]; split_ifs <;> simp [hm]
    rw [sum_eq_zero h0, zero_add]
    have hc : Nat.Coprime (p ^ (k + 1)) q ↔ ¬ p ∣ q := by
      rw [Nat.coprime_pow_left_iff (by omega), hp.coprime_iff_not_dvd]
    have hd1 : dq q (p ^ (0 + 1)) = if p ∣ q then 1 else 0 := by
      rw [zero_add, pow_one, dq_apply, moebius_apply_prime hp]; simp [hp.ne_zero]
    have hd0 : dq q (p ^ 0) = 1 := by rw [pow_zero]; exact (dq_mult q).map_one
    have hp0 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have e1 : k + 1 - (0 + 1) = k := by omega
    have e2 : k + 1 - 0 = k + 1 := by omega
    rw [hd1, hd0, lam_pp hp, lam_pp hp, e1, e2]
    simp only [ne_eq, hp0, not_false_eq_true, true_and, hc]
    by_cases hd : p ∣ q
    · rw [ite_eq_left hd, ite_eq_right (not_not.2 hd), pow_succ]; ring
    · rw [ite_eq_right hd, ite_eq_left hd, pow_succ]; ring

/-! ### Coprimality and partial sums -/

theorem chiq_mul (q a b : ℕ) : chiq q (a * b) = chiq q a * chiq q b := by
  by_cases ha : a = 0
  · simp [chiq_apply, ha]
  by_cases hb : b = 0
  · simp [chiq_apply, hb]
  simp only [chiq_apply, ne_eq, mul_eq_zero, ha, hb, or_self, not_false_eq_true, true_and,
    Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

theorem chiq_sq (q u : ℕ) : chiq q (u * u) = chiq q u := by
  rw [chiq_mul, chiq_apply]; split_ifs <;> simp

theorem chiq_le_one (q n : ℕ) : chiq q n ≤ 1 := by rw [chiq_apply]; split_ifs <;> norm_num

theorem chiq_nonneg (q n : ℕ) : 0 ≤ chiq q n := by rw [chiq_apply]; split_ifs <;> norm_num

/-- `(F χ_q) ∗ (G χ_q) = (F ∗ G) χ_q` (`χ_q` is completely multiplicative). -/
theorem pmul_chiq_mul (F G : ArithmeticFunction ℝ) (q : ℕ) :
    pmul F (chiq q) * pmul G (chiq q) = pmul (F * G) (chiq q) := by
  ext n
  simp only [pmul_apply, ArithmeticFunction.mul_apply, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.1 hx).1, chiq_mul]; ring

/-- `Σ_{n ≤ x} (F ∗ G)(n)/n = Σ_{a ≤ x} F(a)/a · Σ_{d ≤ x/a} G(d)/d`. -/
theorem sum_conv_div (F G : ArithmeticFunction ℝ) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (F * G) n / n =
      ∑ a ∈ Icc 1 ⌊x⌋₊, F a / a * ∑ d ∈ Icc 1 ⌊x / a⌋₊, G d / d := by
  let f : ArithmeticFunction ℝ := ⟨fun n => F n / n, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun n => G n / n, by simp⟩
  have hfg : ∀ n, 0 < n → (f * g) n = (F * G) n / n := by
    intro n hn
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
    refine sum_congr rfl fun y hy => ?_
    have hy' := Nat.mem_divisorsAntidiagonal.1 hy
    have h1 : (y.1 : ℝ) ≠ 0 := by
      have : y.1 ≠ 0 := fun h => by rw [h, zero_mul] at hy'; omega
      exact_mod_cast this
    have h2 : (y.2 : ℝ) ≠ 0 := by
      have : y.2 ≠ 0 := fun h => by rw [h, mul_zero] at hy'; omega
      exact_mod_cast this
    have hn' : (n : ℝ) = y.1 * y.2 := by exact_mod_cast hy'.1.symm
    show F y.1 / y.1 * (G y.2 / y.2) = F y.1 * G y.2 / n
    rw [hn']; field_simp
  have h := sum_Ioc_mul_eq_sum_sum f g ⌊x⌋₊
  rw [show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from rfl]
  rw [← sum_congr rfl fun n hn => hfg n (mem_Ioc.1 hn).1, h]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.floor_div_natCast]; rfl

/-- Reindexing a sum over squares. -/
theorem sum_sq_reindex (f : ℕ → ℝ) (N : ℕ) :
    ∑ a ∈ Icc 1 N, (if a ≠ 0 ∧ IsSquare a then f a else 0) =
      ∑ u ∈ Icc 1 (Nat.sqrt N), f (u * u) := by
  rw [← sum_filter]
  have himg : (Icc 1 N).filter (fun a => a ≠ 0 ∧ IsSquare a) =
      (Icc 1 (Nat.sqrt N)).image (fun u => u * u) := by
    ext a
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h0, ⟨r, rfl⟩⟩
      refine ⟨r, ⟨?_, Nat.le_sqrt.2 h2⟩, rfl⟩
      rcases Nat.eq_zero_or_pos r with hr | hr
      · simp [hr] at h0
      · exact hr
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega)), Nat.le_sqrt.1 h2⟩,
        mul_ne_zero (by omega) (by omega), ⟨u, rfl⟩⟩
  rw [himg, sum_image]
  intro u _ v _ h
  exact Nat.mul_self_inj.1 h

/-! ### The partial sums -/

/-- `m_q(x) = Σ_{n ≤ x, (n,q)=1} μ(n)/n`. -/
noncomputable def mqs (q : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, muq q n / n

/-- `ℓ_q(x) = Σ_{n ≤ x, (n,q)=1} λ(n)/n`. -/
noncomputable def lqs (q : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, pmul lam (chiq q) n / n

/-- `ℓ(x) = Σ_{n ≤ x} λ(n)/n`. -/
noncomputable def ls (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, lam n / n

/-- **Ramaré's Lemma 2.3**: `ℓ_q(x) = Σ_{u² ≤ x, (u,q)=1} m_q(x/u²)/u²`. -/
theorem lqs_eq (q : ℕ) (x : ℝ) :
    lqs q x = ∑ u ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), chiq q u / (u * u : ℕ) * mqs q (x / (u * u : ℕ)) := by
  have e : pmul lam (chiq q) = pmul sqI (chiq q) * muq q := by
    rw [muq, pmul_chiq_mul, ← lam_eq_sqI_mul_moebius]
  rw [lqs, e, sum_conv_div]
  have e2 : ∀ a ∈ Icc 1 ⌊x⌋₊, pmul sqI (chiq q) a / a * ∑ d ∈ Icc 1 ⌊x / a⌋₊, muq q d / d =
      if a ≠ 0 ∧ IsSquare a then chiq q a / a * mqs q (x / a) else 0 := by
    intro a _
    rw [pmul_apply, sqI_apply, mqs]
    split_ifs <;> simp
  rw [sum_congr rfl e2, sum_sq_reindex (fun a => chiq q a / a * mqs q (x / a))]
  refine sum_congr rfl fun u _ => ?_
  rw [chiq_sq]

/-- **Ramaré's Lemma 3.2**: `m_q(x) = Σ_{u² ≤ x, (u,q)=1} μ(u)/u² ℓ_q(x/u²)`. -/
theorem mqs_eq (q : ℕ) (x : ℝ) :
    mqs q x = ∑ u ∈ Icc 1 (Nat.sqrt ⌊x⌋₊),
      (μ u : ℝ) * chiq q u / (u * u : ℕ) * lqs q (x / (u * u : ℕ)) := by
  have e : muq q = pmul msq (chiq q) * pmul lam (chiq q) := by
    rw [muq, pmul_chiq_mul, ← moebius_eq_msq_mul_lam]
  rw [mqs, e, sum_conv_div]
  have e2 : ∀ a ∈ Icc 1 ⌊x⌋₊, pmul msq (chiq q) a / a *
      ∑ d ∈ Icc 1 ⌊x / a⌋₊, pmul lam (chiq q) d / d =
      if a ≠ 0 ∧ IsSquare a then msq a * chiq q a / a * lqs q (x / a) else 0 := by
    intro a _
    rw [pmul_apply, msq_apply, lqs]
    split_ifs with h <;> simp
  rw [sum_congr rfl e2, sum_sq_reindex (fun a => msq a * chiq q a / a * lqs q (x / a))]
  refine sum_congr rfl fun u hu => ?_
  rw [chiq_sq, msq_sq u (by have := (mem_Icc.1 hu).1; omega)]

/-- **Ramaré's Lemma 2.5**: `ℓ_q(x) = Σ_{d ∣ q} μ²(d)/d · ℓ(x/d)`. -/
theorem lqs_eq_dq (q : ℕ) (x : ℝ) :
    lqs q x = ∑ d ∈ Icc 1 ⌊x⌋₊, dq q d / d * ls (x / d) := by
  rw [lqs, lam_chiq_eq, sum_conv_div]; rfl

/-- `ℓ = ℓ_1`, `m = m_1`. -/
theorem lqs_one (x : ℝ) : lqs 1 x = ls x := by
  rw [lqs, ls]; refine sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
  rw [pmul_apply, chiq_apply, ite_eq_left ⟨hn0, Nat.coprime_one_right n⟩, mul_one]

theorem mqs_one (x : ℝ) : mqs 1 x = ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) / n := by
  rw [mqs]; refine sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
  rw [muq, pmul_apply, chiq_apply, ite_eq_left ⟨hn0, Nat.coprime_one_right n⟩, mul_one, intCoe_apply]

end TernaryGoldbach.Prelim

end SecLiouville


