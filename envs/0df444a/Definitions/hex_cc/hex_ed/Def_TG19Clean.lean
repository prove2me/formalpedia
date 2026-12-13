-- Prove2me | Definitions.hex_cc.hex_ed.Def_TG19Clean
-- name    : TG19Clean
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T00:58:43.06084+00:00
-- url     : https://prove2.me/theorems/cced115d-4e76-5613-8163-ef34fee19e78
-- title:
--   Type I port chunk TG19Clean
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG19Clean
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_6f.hex_df.Def_TG14_TypeILogProof
import Definitions.hex_a2.hex_a0.Def_TG15_Eta2LogFourier
import Definitions.hex_13.hex_9f.Def_PrelimAxioms5
import Theorems.hex_5c.hex_c4.Thm_Helfgott_sum_vonMangoldt_div_le_log
import Theorems.hex_a7.hex_6d.Thm_Helfgott_sum_vonMangoldt_lt_book
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/GcdSums.lean ====

/-!
# Sums of `Λ(v)·(q,v)` [H, §6.2.2]

The elementary bounds behind [H, (6.9)] and the bound for `∑ Λ(v) v (v,q)` in §6.2.2:
* `∑_{v ≤ N} Λ(v)(q,v)/v ≤ log N + log q` (so `∑ Λ(v)/(v q_v) ≤ log(Nq)/q`, (6.9));
* `∑_{v ≤ N} Λ(v) v (q,v) ≤ ∑_{v ≤ N} Λ(v) v + N q log q`.

We write `(q,v) = ∑_{d | (q,v)} φ(d)`; for `d = p^j > 1`, the `v = p^α` divisible by `d`
give a geometric series, and `φ(p^j) ∑_{α ≥ j} log p/p^α = log p = Λ(d)`.
-/

open Real Finset
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MinorArcs

/-- `∑_{v ∈ s} f(v)(q,v) = ∑_{d | q} φ(d) ∑_{v ∈ s, d | v} f(v)`. -/
theorem sum_mul_gcd_eq {q : ℕ} (hq : q ≠ 0) (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ s, f v * (Nat.gcd q v : ℝ) =
      ∑ d ∈ q.divisors, (Nat.totient d : ℝ) * ∑ v ∈ s with d ∣ v, f v := by
  have h1 : ∀ v, (Nat.gcd q v : ℝ) = ∑ d ∈ q.divisors, if d ∣ v then (Nat.totient d : ℝ) else 0 := by
    intro v
    have hg : Nat.gcd q v ≠ 0 := Nat.gcd_ne_zero_left hq
    rw [← sum_filter, ← Nat.sum_totient (Nat.gcd q v)]
    push_cast
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    tauto
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- Only the prime powers `v = p^α`, `j ≤ α`, contribute to `∑_{v ≤ N, p^j | v} Λ(v) g(v)`. -/
theorem sum_vonMangoldt_pow_dvd_le {p j N : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) :
    ∑ v ∈ Icc 1 N with p ^ j ∣ v, (Λ v : ℝ) * g v ≤
      Real.log p * ∑ α ∈ Icc j (Nat.log p N), g (p ^ α) := by
  rw [← sum_filter_ne_zero]
  have hsub : {v ∈ {v ∈ Icc 1 N | p ^ j ∣ v} | (Λ v : ℝ) * g v ≠ 0} ⊆
      (Icc j (Nat.log p N)).image (p ^ ·) := by
    intro v hv
    simp only [mem_filter, mem_Icc] at hv
    obtain ⟨⟨⟨hv1, hvN⟩, hdv⟩, hne⟩ := hv
    have hΛ : (Λ v : ℝ) ≠ 0 := left_ne_zero_of_mul hne
    obtain ⟨r, k, hr, hk, rfl⟩ := isPrimePow_nat_iff _ |>.1
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).1
      (hp.dvd_of_dvd_pow ((dvd_pow_self p (by omega)).trans hdv))
    subst hpr
    refine mem_image.2 ⟨k, mem_Icc.2 ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdv,
      Nat.le_log_of_pow_le hp.one_lt hvN⟩, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hg v)).trans (le_of_eq ?_)
  rw [sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h), mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (mem_Icc.1 hα).1; omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- For `d ≠ 1` that is not a prime power, no `v` with `Λ(v) ≠ 0` is divisible by `d`. -/
theorem sum_vonMangoldt_dvd_eq_zero {d : ℕ} (hd : d ≠ 1) (hpp : ¬IsPrimePow d) (s : Finset ℕ)
    (g : ℕ → ℝ) : ∑ v ∈ s with d ∣ v, (Λ v : ℝ) * g v = 0 := by
  refine sum_eq_zero fun v hv => ?_
  have hdv := (mem_filter.1 hv).2
  by_cases h : IsPrimePow v
  · exact absurd (h.dvd hdv hd) hpp
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h, zero_mul]

/-- `φ(d) ∑_{v ≤ N, d | v} Λ(v)/v ≤ Λ(d)` for `d ≠ 1`. -/
theorem totient_mul_sum_vonMangoldt_div_le {d : ℕ} (hd : d ≠ 1) (N : ℕ) :
    (Nat.totient d : ℝ) * ∑ v ∈ Icc 1 N with d ∣ v, (Λ v : ℝ) * (1 / v) ≤ Λ d := by
  by_cases hpp : IsPrimePow d
  · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hS := sum_vonMangoldt_pow_dvd_le hp hj (fun v => 1 / (v : ℝ)) (fun n => by positivity) (N := N)
    have hgeo : ∑ α ∈ Icc j (Nat.log p N), 1 / ((p ^ α : ℕ) : ℝ) ≤ (p : ℝ)⁻¹ ^ j / (1 - (p : ℝ)⁻¹) := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      calc
        ∑ α ∈ Ico j (Nat.log p N + 1), 1 / ((p ^ α : ℕ) : ℝ)
            = ∑ α ∈ Ico j (Nat.log p N + 1), ((p : ℝ)⁻¹) ^ α := by
                refine Finset.sum_congr rfl ?_
                intro α hα
                push_cast; rw [inv_pow, one_div]
        _ ≤ (p : ℝ)⁻¹ ^ j / (1 - (p : ℝ)⁻¹) :=
            geom_sum_Ico_le_of_lt_one (x := (p : ℝ)⁻¹) (m := j) (n := Nat.log p N + 1)
              (by positivity) (inv_lt_one_of_one_lt₀ hp1)
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.totient_prime_pow hp hj]
    have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
    have hphi : (0 : ℝ) ≤ ((p ^ (j - 1) * (p - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((p ^ (j - 1) * (p - 1) : ℕ) : ℝ) * ∑ v ∈ Icc 1 N with p ^ j ∣ v, (Λ v : ℝ) * (1 / v)
        ≤ ((p ^ (j - 1) * (p - 1) : ℕ) : ℝ) * (Real.log p * ((p : ℝ)⁻¹ ^ j / (1 - (p : ℝ)⁻¹))) :=
          mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left hgeo hlog)) hphi
      _ = Real.log p := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
          obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [Nat.add_sub_cancel, inv_pow, pow_succ]
          have hp' : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp
  · rw [sum_vonMangoldt_dvd_eq_zero hd hpp, mul_zero,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp]

/-- `φ(d) ∑_{v ≤ N, d | v} Λ(v) v ≤ Λ(d) d N` for `d ≠ 1`. -/
theorem totient_mul_sum_vonMangoldt_mul_le {d : ℕ} (hd : d ≠ 1) (N : ℕ) :
    (Nat.totient d : ℝ) * ∑ v ∈ Icc 1 N with d ∣ v, (Λ v : ℝ) * v ≤ Λ d * d * N := by
  by_cases hpp : IsPrimePow d
  · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hS := sum_vonMangoldt_pow_dvd_le hp hj (fun v => (v : ℝ)) (fun n => by positivity) (N := N)
    have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.totient_prime_pow hp hj]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    set K := Nat.log p N
    have hgeo : ∑ α ∈ Icc j K, ((p ^ α : ℕ) : ℝ) ≤ p * N / (p - 1) := by
      have hsub : Icc j K ⊆ range (K + 1) := fun α hα => by
        simp only [mem_Icc] at hα; simp only [mem_range]; omega
      refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      push_cast
      rw [geom_sum_eq hp1.ne', le_div_iff₀ (by linarith), div_mul_cancel₀ _ (by linarith)]
      have hK : ((p ^ K : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.pow_log_le_self p hN.ne'
      push_cast at hK
      rw [pow_succ]; nlinarith
    calc ((p ^ (j - 1) * (p - 1) : ℕ) : ℝ) * ∑ v ∈ Icc 1 N with p ^ j ∣ v, (Λ v : ℝ) * v
        ≤ ((p ^ (j - 1) * (p - 1) : ℕ) : ℝ) * (Real.log p * (p * N / (p - 1))) :=
          mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left hgeo hlog))
            (Nat.cast_nonneg _)
      _ = Real.log p * ((p ^ j : ℕ) : ℝ) * N := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
          obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          have hp' : (p : ℝ) - 1 ≠ 0 := by linarith
          rw [Nat.add_sub_cancel]
          push_cast
          field_simp
          ring
  · rw [sum_vonMangoldt_dvd_eq_zero hd hpp, mul_zero,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp]; simp

/-- The `d = 1` term of `sum_mul_gcd_eq`. -/
theorem sum_mul_gcd_split {q : ℕ} (hq : q ≠ 0) (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ s, f v * (Nat.gcd q v : ℝ) =
      ∑ v ∈ s, f v + ∑ d ∈ q.divisors.erase 1, (Nat.totient d : ℝ) * ∑ v ∈ s with d ∣ v, f v := by
  rw [sum_mul_gcd_eq hq, ← add_sum_erase _ _ (Nat.one_mem_divisors.2 hq)]
  simp

variable [Fact TernaryGoldbach.PlattGRH] in
/-- **[H, (6.9)]**: `∑_{v ≤ N} Λ(v)(q,v)/v ≤ log N + log q`. -/
theorem sum_vonMangoldt_gcd_div_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) :
    ∑ v ∈ Icc 1 N, (Λ v : ℝ) * (1 / v) * Nat.gcd q v ≤ Real.log N + Real.log q := by
  rw [sum_mul_gcd_split (by omega)]
  have h1 : ∑ v ∈ Icc 1 N, (Λ v : ℝ) * (1 / v) ≤ Real.log N := by
    have := Helfgott.sum_vonMangoldt_div_le_log N (by exact_mod_cast hN)
    simpa [Nat.floor_natCast, div_eq_mul_inv] using this
  have h2 : ∑ d ∈ q.divisors.erase 1, (Nat.totient d : ℝ) *
      ∑ v ∈ Icc 1 N with d ∣ v, (Λ v : ℝ) * (1 / v) ≤ Real.log q := by
    calc _ ≤ ∑ d ∈ q.divisors.erase 1, (Λ d : ℝ) :=
          sum_le_sum fun d hd => totient_mul_sum_vonMangoldt_div_le (ne_of_mem_erase hd) N
      _ ≤ ∑ d ∈ q.divisors, (Λ d : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
      _ = Real.log q := ArithmeticFunction.vonMangoldt_sum
  linarith

/-- [H, §6.2.2]: `∑_{v ≤ N} Λ(v) v (q,v) ≤ ∑_{v ≤ N} Λ(v) v + N q log q`. -/
theorem sum_vonMangoldt_mul_gcd_le {q N : ℕ} (hq : 1 ≤ q) :
    ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v * Nat.gcd q v ≤
      ∑ v ∈ Icc 1 N, (Λ v : ℝ) * v + N * q * Real.log q := by
  rw [sum_mul_gcd_split (by omega)]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : ∑ d ∈ q.divisors.erase 1, (Nat.totient d : ℝ) *
      ∑ v ∈ Icc 1 N with d ∣ v, (Λ v : ℝ) * v ≤ N * q * Real.log q := by
    calc _ ≤ ∑ d ∈ q.divisors.erase 1, (Λ d : ℝ) * d * N :=
          sum_le_sum fun d hd => totient_mul_sum_vonMangoldt_mul_le (ne_of_mem_erase hd) N
      _ ≤ ∑ d ∈ q.divisors.erase 1, (Λ d : ℝ) * q * N := by
          refine sum_le_sum fun d hd => ?_
          have : (d : ℝ) ≤ q := by exact_mod_cast Nat.divisor_le (mem_of_mem_erase hd)
          have := ArithmeticFunction.vonMangoldt_nonneg (n := d)
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          gcongr
      _ ≤ ∑ d ∈ q.divisors, (Λ d : ℝ) * q * N :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by
            have := ArithmeticFunction.vonMangoldt_nonneg (n := ‹ℕ›); positivity
      _ = N * q * Real.log q := by
          rw [← sum_mul, ← sum_mul, ArithmeticFunction.vonMangoldt_sum]; ring
  linarith

/-- (6.9) for a subset `s ⊆ [1, N]`: `∑_{v ∈ s} Λ(v)(q,v)/v ≤ ∑_{v ∈ s} Λ(v)/v + log q`. -/
theorem sum_vonMangoldt_gcd_div_subset_le {q N : ℕ} (hq : 1 ≤ q) {s : Finset ℕ}
    (hs : s ⊆ Icc 1 N) :
    ∑ v ∈ s, (Λ v : ℝ) * (1 / v) * Nat.gcd q v ≤ ∑ v ∈ s, (Λ v : ℝ) * (1 / v) + Real.log q := by
  rw [sum_mul_gcd_split (by omega)]
  have h2 : ∑ d ∈ q.divisors.erase 1, (Nat.totient d : ℝ) *
      ∑ v ∈ s with d ∣ v, (Λ v : ℝ) * (1 / v) ≤ Real.log q := by
    calc _ ≤ ∑ d ∈ q.divisors.erase 1, (Λ d : ℝ) := by
          refine sum_le_sum fun d hd => le_trans ?_
            (totient_mul_sum_vonMangoldt_div_le (ne_of_mem_erase hd) N)
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) fun v _ _ =>
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      _ ≤ ∑ d ∈ q.divisors, (Λ d : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
      _ = Real.log q := ArithmeticFunction.vonMangoldt_sum
  linarith

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/Vaughan.lean ====

/-!
# Vaughan's identity

For `U, V ≥ 0`, writing `f_{≤U}` for `f` truncated to `n ≤ U` and `f_{>U} = f - f_{≤U}`,

`Λ = Λ_{≤V} + μ_{≤U} * log - μ_{≤U} * Λ_{≤V} * 1 + μ_{>U} * Λ_{>V} * 1`

as Dirichlet convolutions.  In particular, for `n > V`,
`Λ(n) = (μ_{≤U} * log)(n) - (μ_{≤U} * Λ_{≤V} * 1)(n) + (μ_{>U} * Λ_{>V} * 1)(n)`.

This is [H, (3.6)], the starting point of the minor-arc estimates of [H, Part I].  [H, (3.6)]
prints `+ μ_{≤U} * Λ_{≤V} * 1`; the derivation that follows it, and (3.8), have `-`.

Proved, with no `sorry`.
-/

open ArithmeticFunction (log coe_moebius_mul_coe_zeta vonMangoldt_mul_zeta)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TernaryGoldbach.MinorArcs

/-- The truncation `f_{≤U}(n) = f(n) [n ≤ U]`. -/
def trunc (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

theorem sub_apply' (f g : ArithmeticFunction ℝ) (n : ℕ) : (f - g) n = f n - g n := rfl

@[simp] theorem trunc_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    trunc f U n = if n ≤ U then f n else 0 := rfl

/-- **Vaughan's identity**, as an identity of arithmetic functions. -/
theorem vaughan (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      trunc Λ V + trunc μ U * ArithmeticFunction.log - trunc μ U * trunc Λ V * ζ +
        ((μ : ArithmeticFunction ℝ) - trunc μ U) * (Λ - trunc Λ V) * ζ := by
  have h1 : (μ : ArithmeticFunction ℝ) * ζ = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have h2 : (Λ : ArithmeticFunction ℝ) * ζ = ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  linear_combination (-(Λ : ArithmeticFunction ℝ) + trunc Λ V) * h1 + trunc μ U * h2

/-- **Vaughan's identity**, pointwise for `n > V`. -/
theorem vaughan_apply {U V n : ℕ} (hn : V < n) :
    Λ n = (trunc μ U * ArithmeticFunction.log) n - (trunc μ U * trunc Λ V * ζ) n +
      (((μ : ArithmeticFunction ℝ) - trunc μ U) * (Λ - trunc Λ V) * ζ) n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan U V)
  simp only [ArithmeticFunction.add_apply, sub_apply', trunc_apply, if_neg (not_le.2 hn), zero_add] at h
  exact h

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/S1Lemma.lean ====

/-!
# Lemma 5.1.1 [H] (case `v = 2`)

* `sum_odd_inv_sqrt_le`: `∑_{t ≤ Y odd} 1/√t ≤ √Y`;
* `sum_odd_rpow_le_zeta`: `∑_{d ≤ K odd} d^{-3/2} ≤ (1 - 2^{-3/2}) ζ(3/2)`;
* `sum_odd_divisors_le`: `∑_{r ≤ y odd} ∑_{d | r} 1/√(rd) ≤ (1 - 2^{-3/2}) ζ(3/2) √y`;
* `lemma_5_1_1`: [H, (5.9)–(5.11)] for `v = 2`.
-/

open Real Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs
open TernaryGoldbach.Prelim

/-! ### Sums over odd integers -/

theorem sum_filter_odd_Icc (K : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ (Icc 1 K).filter Odd, g t = ∑ i ∈ range ((K + 1) / 2), g (2 * i + 1) := by
  symm
  refine sum_nbij' (fun i => 2 * i + 1) (fun t => t / 2) (fun i hi => ?_) (fun t ht => ?_)
    (fun i _ => ?_) (fun t ht => ?_) (fun _ _ => rfl)
  · simp only [mem_range] at hi
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩
  · simp only [mem_filter, mem_Icc] at ht
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := ht
    simp only [mem_range]; omega
  · omega
  · simp only [mem_filter, mem_Icc] at ht
    obtain ⟨_, ⟨k, rfl⟩⟩ := ht
    omega

theorem sum_range_inv_sqrt_odd (j : ℕ) :
    ∑ i ∈ range j, 1 / √(2 * i + 1 : ℝ) ≤ √(2 * j - 1 : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : 0 < √(2 * j + 1 : ℝ) := sqrt_pos.2 (by linarith)
    have h2 : √(2 * (j : ℝ) - 1) ≤ 2 * j / √(2 * j + 1) := by
      rw [le_div_iff₀ h1, ← sqrt_mul (by linarith), sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    have h3 : 2 * (j : ℝ) / √(2 * j + 1) + 1 / √(2 * j + 1) = √(2 * j + 1) := by
      rw [← add_div, div_eq_iff h1.ne', mul_self_sqrt (by linarith)]
    push_cast
    calc ∑ i ∈ range j, 1 / √(2 * (i : ℝ) + 1) + 1 / √(2 * j + 1)
        ≤ √(2 * (j : ℝ) - 1) + 1 / √(2 * j + 1) := by gcongr
      _ ≤ √(2 * (j : ℝ) + 1) := by linarith
      _ = √(2 * ((j : ℝ) + 1) - 1) := by try ring_nf

/-- `∑_{t ≤ K odd} 1/√t ≤ √K`. -/
theorem sum_odd_inv_sqrt_le (K : ℕ) :
    ∑ t ∈ (Icc 1 K).filter Odd, 1 / √(t : ℝ) ≤ √(K : ℝ) := by
  rw [sum_filter_odd_Icc]
  push_cast
  refine (sum_range_inv_sqrt_odd _).trans (sqrt_le_sqrt ?_)
  have : 2 * ((K + 1) / 2) ≤ K + 1 := Nat.mul_div_le _ _
  have : (2 * ((K + 1) / 2 : ℕ) : ℝ) ≤ K + 1 := by exact_mod_cast this
  linarith

theorem zeta_three_halves_eq :
    (riemannZeta (3 / 2)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num)]
  have : ∑' n : ℕ, 1 / (n : ℂ) ^ (3 / 2 : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat 3, ← Complex.ofReal_ofNat 2,
      ← Complex.ofReal_div, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [this, Complex.ofReal_re]

/-- `∑_{d ≤ K odd} d^{-3/2} ≤ (1 - 2^{-3/2}) ζ(3/2)`. -/
theorem sum_odd_rpow_le_zeta (K : ℕ) :
    ∑ d ∈ (Icc 1 K).filter Odd, 1 / (d : ℝ) ^ (3 / 2 : ℝ) ≤
      (1 - 2 ^ (-(3 / 2) : ℝ)) * (riemannZeta (3 / 2)).re := by
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hf : Summable f := Real.summable_one_div_nat_rpow.2 (by norm_num)
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [f]; positivity
  have heven : ∀ k : ℕ, f (2 * k) = 2 ^ (-(3 / 2) : ℝ) * f k := fun k => by
    simp only [f]; push_cast
    rw [mul_rpow (by norm_num) (Nat.cast_nonneg _), rpow_neg (by norm_num)]
    field_simp
  have hse : Summable fun k => f (2 * k) := by
    simp_rw [heven]; exact hf.mul_left _
  have hso : Summable fun k => f (2 * k + 1) :=
    hf.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd hse hso
  simp_rw [heven] at hsplit
  rw [tsum_mul_left] at hsplit
  have hodd : ∑' k, f (2 * k + 1) = (1 - 2 ^ (-(3 / 2) : ℝ)) * ∑' n, f n := by linarith
  rw [zeta_three_halves_eq, ← show ∑' n, f n = ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) from rfl,
    ← hodd, sum_filter_odd_Icc]
  exact hso.sum_le_tsum _ (fun i _ => hf0 _)

theorem one_sub_two_rpow_pos : (0 : ℝ) < 1 - 2 ^ (-(3 / 2) : ℝ) := by
  have : (2 : ℝ) ^ (-(3 / 2) : ℝ) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  linarith

theorem zeta_three_halves_nonneg : 0 ≤ (riemannZeta (3 / 2)).re := by
  rw [zeta_three_halves_eq]; exact tsum_nonneg fun n => by positivity

theorem rpow_three_halves (d : ℝ) (hd : 0 ≤ d) : d ^ (3 / 2 : ℝ) = d * √d := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, sqrt_eq_rpow]
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_rpow (by norm_num)]; simp
  rw [rpow_add hd, rpow_one]

/-- `∑_{r ≤ y odd} ∑_{d | r} 1/√(rd) ≤ (1 - 2^{-3/2}) ζ(3/2) √y`. -/
theorem sum_odd_divisors_le {y : ℝ} (hy : 0 ≤ y) :
    ∑ r ∈ (Icc 1 ⌊y⌋₊).filter Odd, ∑ d ∈ r.divisors, 1 / √((r : ℝ) * d) ≤
      (1 - 2 ^ (-(3 / 2) : ℝ)) * (riemannZeta (3 / 2)).re * √y := by
  set K := ⌊y⌋₊
  set F := (Icc 1 K).filter Odd
  rw [sum_comm' (t' := F) (s' := fun d => F.filter (d ∣ ·))]
  swap
  · intro r d
    simp only [F, mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ho⟩, hd, hr0⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      exact ⟨⟨⟨⟨h1, h2⟩, ho⟩, hd⟩, ⟨hd0, (Nat.le_of_dvd (by omega) hd).trans h2⟩,
        Odd.of_dvd_nat ho hd⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, ho⟩, hd⟩, _⟩
      exact ⟨⟨⟨h1, h2⟩, ho⟩, hd, by omega⟩
  rw [mul_comm _ (√y)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_odd_rpow_le_zeta K) (sqrt_nonneg y))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  simp only [F, mem_filter, mem_Icc] at hd
  obtain ⟨⟨hd1, hdK⟩, hdo⟩ := hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  -- Inner sum over multiples `r = d t`.
  have himg : F.filter (d ∣ ·) = ((Icc 1 (K / d)).filter Odd).image (d * ·) := by
    ext r
    simp only [F, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ho⟩, ⟨t, rfl⟩⟩
      refine ⟨t, ⟨⟨?_, ?_⟩, (Nat.odd_mul.1 ho).2⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos t with rfl | ht
        · simp at h1
        · exact ht
      · exact (Nat.le_div_iff_mul_le hd1).2 (by rw [mul_comm]; exact h2)
    · rintro ⟨t, ⟨⟨h1, h2⟩, ho⟩, rfl⟩
      refine ⟨⟨⟨Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩, Nat.odd_mul.2 ⟨hdo, ho⟩⟩,
        dvd_mul_right _ _⟩
      have := (Nat.le_div_iff_mul_le hd1).1 h2
      rw [mul_comm]; exact this
  rw [himg, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd1 h)]
  have hterm : ∀ t ∈ (Icc 1 (K / d)).filter Odd,
      1 / √(((d * t : ℕ) : ℝ) * d) = 1 / d * (1 / √(t : ℝ)) := by
    intro t _
    push_cast
    rw [show (d : ℝ) * t * d = d ^ 2 * t by ring, sqrt_mul (by positivity), sqrt_sq hd0.le]
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  have h1 := sum_odd_inv_sqrt_le (K / d)
  have h2 : ((K / d : ℕ) : ℝ) ≤ y / d := by
    refine (Nat.cast_div_le).trans ?_
    gcongr; exact Nat.floor_le hy
  calc 1 / (d : ℝ) * ∑ t ∈ (Icc 1 (K / d)).filter Odd, 1 / √(t : ℝ)
      ≤ 1 / d * √(y / d) := by
        gcongr; exact h1.trans (sqrt_le_sqrt h2)
    _ = √y * (1 / (d : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [rpow_three_halves _ hd0.le, sqrt_div' _ hd0.le]
        have : 0 < √(d : ℝ) := sqrt_pos.2 hd0
        field_simp

/-! ### Lemma 5.1.1 -/

theorem sum_divisors_mul_le (m n : ℕ) (g : ℕ → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ e ∈ (m * n).divisors, g e ≤ ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, ← sum_product' (f := fun a b => g (a * b))]
  rw [sum_comp (f := g) (g := fun p : ℕ × ℕ => p.1 * p.2)]
  refine sum_le_sum fun e he => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 he
  have : 1 ≤ #{q ∈ m.divisors ×ˢ n.divisors | q.1 * q.2 = p.1 * p.2} :=
    card_pos.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
  rw [nsmul_eq_mul]
  exact le_mul_of_one_le_left (hg _) (by exact_mod_cast this)

theorem sigma_one_two : σ 1 2 = 3 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors Nat.prime_two]

theorem sum_divisors_two_inv_sqrt : ∑ d ∈ (2 : ℕ).divisors, 1 / √(d : ℝ) = 1 + 1 / √2 := by
  rw [Nat.Prime.divisors Nat.prime_two, sum_pair (by norm_num)]; simp

/-- Lower end of the `l`-range in [H, (5.9)]: `max(z/(y r₁), z/(y r₂), z/(2 r₁ r₂))`. -/
noncomputable def aL (y z : ℝ) (r₁ r₂ : ℕ) : ℝ :=
  max (max (z / (y * r₁)) (z / (y * r₂))) (z / (2 * r₁ * r₂))

/-- Upper end of the `l`-range in [H, (5.9)]: `z/(r₁ r₂)`. -/
noncomputable def bL (z : ℝ) (r₁ r₂ : ℕ) : ℝ := z / (r₁ * r₂)

/-- The weight `1 - max(1/2, r₁/y, r₂/y)` in [H, (5.10)]. -/
noncomputable def wM (y : ℝ) (r₁ r₂ : ℕ) : ℝ := 1 - max (1 / 2) (max (r₁ / y) (r₂ / y))

/-- `A(r) = ∑_{d | r} 1/√(rd)`. -/
noncomputable def divA (r : ℕ) : ℝ := ∑ d ∈ r.divisors, 1 / √((r : ℝ) * d)

theorem divA_nonneg (r : ℕ) : 0 ≤ divA r := sum_nonneg fun _ _ => by positivity

/-- The error for one pair `(r₁, r₂)` in Lemma 5.1.1. -/
theorem lemma_5_1_1_term {y z : ℝ} (hy : 0 < y) (hz : 0 < z) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ Icc 1 ⌊y⌋₊) (hr₂ : r₂ ∈ Icc 1 ⌊y⌋₊) :
    |if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
        (μ r₁ : ℝ) * μ r₂ * (cntSq (2 * (r₁ * r₂)) (aL y z r₁ r₂) (bL z r₁ r₂) -
          4 * z / π ^ 2 / ((σ 1 r₁ : ℝ) * σ 1 r₂) * wM y r₁ r₂) else 0| ≤
      1.27 * √z * (1 + 1 / √2) * ((if Odd r₁ then divA r₁ else 0) *
        (if Odd r₂ then divA r₂ else 0)) := by
  have hE0 : 0 ≤ 1.27 * √z * (1 + 1 / √2) * ((if Odd r₁ then divA r₁ else 0) *
      (if Odd r₂ then divA r₂ else 0)) := by
    have := divA_nonneg r₁; have := divA_nonneg r₂
    split_ifs <;> positivity
  by_cases hg : Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂)
  swap
  · rw [if_neg hg, abs_zero]; exact hE0
  rw [if_pos hg]
  obtain ⟨hcop, hodd⟩ := hg
  rw [if_pos (Nat.odd_mul.1 hodd).1, if_pos (Nat.odd_mul.1 hodd).2]
  simp only [mem_Icc] at hr₁ hr₂
  have hr₁y : (r₁ : ℝ) ≤ y := (Nat.cast_le.2 hr₁.2).trans (Nat.floor_le hy.le)
  have hr₂y : (r₂ : ℝ) ≤ y := (Nat.cast_le.2 hr₂.2).trans (Nat.floor_le hy.le)
  have hr₁0 : (0 : ℝ) < r₁ := by exact_mod_cast hr₁.1
  have hr₂0 : (0 : ℝ) < r₂ := by exact_mod_cast hr₂.1
  by_cases hμ : (μ r₁ : ℝ) * μ r₂ = 0
  · rw [hμ, zero_mul, abs_zero]
    have := divA_nonneg r₁; have := divA_nonneg r₂; positivity
  have hsq₁ : Squarefree r₁ := by
    by_contra h; apply hμ; simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  have hsq₂ : Squarefree r₂ := by
    by_contra h; apply hμ; simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  have hcop2 : Nat.Coprime 2 (r₁ * r₂) := Nat.coprime_two_left.2 hodd
  have hP : Squarefree (2 * (r₁ * r₂)) :=
    Nat.squarefree_mul_iff.2 ⟨hcop2, Nat.prime_two.squarefree,
      Nat.squarefree_mul_iff.2 ⟨hcop, hsq₁, hsq₂⟩⟩
  -- The interval.
  set c := z / ((r₁ : ℝ) * r₂) with hc
  have hc0 : 0 < c := by positivity
  have haL : aL y z r₁ r₂ = c * max (1 / 2) (max (r₁ / y) (r₂ / y)) := by
    have e1 : z / (y * r₁) = c * (r₂ / y) := by rw [hc]; field_simp
    have e2 : z / (y * r₂) = c * (r₁ / y) := by rw [hc]; field_simp
    have e3 : z / (2 * r₁ * r₂) = c * (1 / 2) := by rw [hc]; field_simp
    rw [aL, e1, e2, e3, ← mul_max_of_nonneg _ _ hc0.le, ← mul_max_of_nonneg _ _ hc0.le,
      max_comm, max_comm ((r₂ : ℝ) / y)]
  have hbL : bL z r₁ r₂ = c := rfl
  have hM1 : max (1 / 2) (max ((r₁ : ℝ) / y) (r₂ / y)) ≤ 1 :=
    max_le (by norm_num) (max_le ((div_le_one hy).2 hr₁y) ((div_le_one hy).2 hr₂y))
  have ha0 : 0 ≤ aL y z r₁ r₂ := by rw [haL]; positivity
  have hab : aL y z r₁ r₂ ≤ bL z r₁ r₂ := by
    rw [haL, hbL]; exact mul_le_of_le_one_right hc0.le hM1
  have hb2 : bL z r₁ r₂ ≤ 2 * aL y z r₁ r₂ := by
    rw [haL, hbL]
    have : (1 / 2 : ℝ) ≤ max (1 / 2) (max ((r₁ : ℝ) / y) (r₂ / y)) := le_max_left _ _
    nlinarith
  have hcnt := cntSq_approx hP ha0 hab hb2
  -- The main term.
  have hσ : (σ 1 (2 * (r₁ * r₂)) : ℝ) = 3 * ((σ 1 r₁ : ℝ) * σ 1 r₂) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_two]
    push_cast; ring
  have hσ0 : (0 : ℝ) < (σ 1 r₁ : ℝ) * σ 1 r₂ := by
    have h1 : 0 < σ 1 r₁ := ArithmeticFunction.sigma_pos _ _ (by omega)
    have h2 : 0 < σ 1 r₂ := ArithmeticFunction.sigma_pos _ _ (by omega)
    positivity
  have hmain : (bL z r₁ r₂ - aL y z r₁ r₂) *
      (6 / π ^ 2 * (((2 * (r₁ * r₂) : ℕ) : ℝ) / σ 1 (2 * (r₁ * r₂)))) =
      4 * z / π ^ 2 / ((σ 1 r₁ : ℝ) * σ 1 r₂) * wM y r₁ r₂ := by
    rw [haL, hbL, hσ, wM, hc]
    push_cast
    field_simp
    ring
  rw [hmain] at hcnt
  rw [abs_mul]
  have hμ1 : |(μ r₁ : ℝ) * μ r₂| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_moebius_le_one_real _) (abs_moebius_le_one_real _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  refine (mul_le_of_le_one_left (abs_nonneg _) hμ1).trans (hcnt.trans ?_)
  -- The error sum.
  set g : ℕ → ℝ := fun e => √(bL z r₁ r₂ / e)
  have hg0 : ∀ e, 0 ≤ g e := fun e => sqrt_nonneg _
  calc ∑ e ∈ (2 * (r₁ * r₂)).divisors, fsq √(bL z r₁ r₂ / e)
      ≤ ∑ e ∈ (2 * (r₁ * r₂)).divisors, 1.27 * g e :=
        sum_le_sum fun e _ => fsq_le (sqrt_nonneg _)
    _ = 1.27 * ∑ e ∈ (2 * (r₁ * r₂)).divisors, g e := by rw [mul_sum]
    _ ≤ 1.27 * ∑ d₃ ∈ (2 : ℕ).divisors, ∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          g (d₃ * (d₁ * d₂)) := by
        gcongr
        refine (sum_divisors_mul_le 2 (r₁ * r₂) g hg0).trans (sum_le_sum fun d₃ _ => ?_)
        exact sum_divisors_mul_le r₁ r₂ (fun e => g (d₃ * e)) (fun e => hg0 _)
    _ = 1.27 * √z * (1 + 1 / √2) * (divA r₁ * divA r₂) := by
        have key : ∀ d₃ ∈ (2 : ℕ).divisors, ∀ d₁ ∈ r₁.divisors, ∀ d₂ ∈ r₂.divisors,
            g (d₃ * (d₁ * d₂)) = √z * (1 / √(d₃ : ℝ)) *
              ((1 / √((r₁ : ℝ) * d₁)) * (1 / √((r₂ : ℝ) * d₂))) := by
          intro d₃ hd₃ d₁ hd₁ d₂ hd₂
          have h3 : (0 : ℝ) < d₃ := by exact_mod_cast Nat.pos_of_mem_divisors hd₃
          have h1 : (0 : ℝ) < d₁ := by exact_mod_cast Nat.pos_of_mem_divisors hd₁
          have h2 : (0 : ℝ) < d₂ := by exact_mod_cast Nat.pos_of_mem_divisors hd₂
          simp only [g, bL]
          push_cast
          rw [show z / (r₁ * r₂) / (d₃ * (d₁ * d₂)) = z / (d₃ * ((r₁ * d₁) * (r₂ * d₂))) by
            field_simp]
          rw [sqrt_div' _ (by positivity), sqrt_mul (by positivity), sqrt_mul (by positivity)]
          have : 0 < √(d₃ : ℝ) := sqrt_pos.2 h3
          have : 0 < √((r₁ : ℝ) * d₁) := sqrt_pos.2 (by positivity)
          have : 0 < √((r₂ : ℝ) * d₂) := sqrt_pos.2 (by positivity)
          field_simp
        rw [sum_congr rfl fun d₃ hd₃ => sum_congr rfl fun d₁ hd₁ =>
          sum_congr rfl fun d₂ hd₂ => key d₃ hd₃ d₁ hd₁ d₂ hd₂]
        rw [← sum_divisors_two_inv_sqrt, divA, divA]
        simp_rw [← mul_sum, ← sum_mul]
        rw [← mul_sum]
        ring

/-- **Lemma 5.1.1** [H, (5.9)–(5.11)], `v = 2`: for `y, z > 0`,
`∑_{r₁, r₂ ≤ y, (r₁,r₂)=1, r₁r₂ odd} μ(r₁)μ(r₂) #{l ∈ (a, b] : l sq-free, (l, 2r₁r₂) = 1}`
`= (4z/π²) ∑ μ(r₁)μ(r₂)/(σ(r₁)σ(r₂)) (1 - max(1/2, r₁/y, r₂/y))`
`+ O*(1.27 (1 + 1/√2) ((1 - 2^{-3/2}) ζ(3/2))² y √z)`, where
`(a, b] = (max(z/(y r₁), z/(y r₂), z/(2 r₁ r₂)), z/(r₁ r₂)]`. -/
theorem lemma_5_1_1 {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    |∑ r₁ ∈ Icc 1 ⌊y⌋₊, ∑ r₂ ∈ Icc 1 ⌊y⌋₊,
      (if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
        (μ r₁ : ℝ) * μ r₂ * (cntSq (2 * (r₁ * r₂)) (aL y z r₁ r₂) (bL z r₁ r₂) -
          4 * z / π ^ 2 / ((σ 1 r₁ : ℝ) * σ 1 r₂) * wM y r₁ r₂) else 0)| ≤
      1.27 * (1 + 1 / √2) * ((1 - 2 ^ (-(3 / 2) : ℝ)) * (riemannZeta (3 / 2)).re) ^ 2 *
        y * √z := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun r₁ hr₁ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun r₂ hr₂ => lemma_5_1_1_term hy hz hr₁ hr₂)).trans ?_
  simp_rw [← mul_sum, ← sum_mul]
  rw [← sq, ← sum_filter]
  have hA := sum_odd_divisors_le hy.le
  have hA0 : 0 ≤ ∑ r ∈ (Icc 1 ⌊y⌋₊).filter Odd, divA r := sum_nonneg fun r _ => divA_nonneg r
  have hsq : (∑ r ∈ (Icc 1 ⌊y⌋₊).filter Odd, divA r) ^ 2 ≤
      ((1 - 2 ^ (-(3 / 2) : ℝ)) * (riemannZeta (3 / 2)).re * √y) ^ 2 :=
    pow_le_pow_left₀ hA0 hA 2
  rw [mul_pow, sq_sqrt hy.le] at hsq
  have : 0 ≤ 1.27 * √z * (1 + 1 / √2) := by positivity
  calc 1.27 * √z * (1 + 1 / √2) * (∑ r ∈ (Icc 1 ⌊y⌋₊).filter Odd, divA r) ^ 2
      ≤ 1.27 * √z * (1 + 1 / √2) *
          (((1 - 2 ^ (-(3 / 2) : ℝ)) * (riemannZeta (3 / 2)).re) ^ 2 * y) := by gcongr
    _ = _ := by ring

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeIINumerics.lean ====

/-!
# Numerical facts for [H, Lemma 5.2.3, (5.51)]
-/

open Real

namespace TernaryGoldbach.MinorArcs

/-- `e^{0.50136} ≥ 1.65096` (so `σ₀ = 0.30286 ≥ e^{-2·0.25068}/2`). -/
theorem exp_50136_ge : (1.65096 : ℝ) ≤ Real.exp 0.50136 := by
  have h1 : (1.648721 : ℝ) ≤ Real.exp (1 / 2) := by
    have he := Real.exp_one_gt_d9
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have h2 : (1.00136 : ℝ) ≤ Real.exp 0.00136 := by
    have := Real.add_one_le_exp (0.00136 : ℝ); linarith
  have : Real.exp 0.50136 = Real.exp (1 / 2) * Real.exp 0.00136 := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

/-- `2 log z ≤ z - 1/z` for `z ≥ 1` (platform axiom stub). -/
axiom two_log_le_sub_inv {z : ℝ} (hz : 1 ≤ z) : 2 * Real.log z ≤ z - 1 / z

/-- `T(z) = (z² - 2/7)/(A(z² - 2/7) + 3/2) + (z²/2 - 2/7)/(A(z²/2 - 2/7) + 3/2)`. -/
noncomputable def Tz (A z : ℝ) : ℝ :=
  (z ^ 2 - 2 / 7) / (A * (z ^ 2 - 2 / 7) + 3 / 2) + (z ^ 2 / 2 - 2 / 7) / (A * (z ^ 2 / 2 - 2 / 7) + 3 / 2)

theorem frac_mono {A v v' : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hvv : v ≤ v') :
    v / (A * v + 3 / 2) ≤ v' / (A * v' + 3 / 2) := by
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith

theorem frac_anti {A A' v : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') (hv : 0 ≤ v) :
    v / (A' * v + 3 / 2) ≤ v / (A * v + 3 / 2) := by
  apply div_le_div_of_nonneg_left hv (by positivity); nlinarith

theorem Tz_mono {A A' z z' : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') (hz : 1 ≤ z) (hzz : z ≤ z') :
    Tz A' z ≤ Tz A z' := by
  unfold Tz
  have h1 : z ^ 2 ≤ z' ^ 2 := by nlinarith
  have hz2 : 1 ≤ z ^ 2 := by nlinarith
  refine add_le_add ((frac_anti hA hAA (by linarith)).trans (frac_mono hA (by linarith) (by linarith)))
    ((frac_anti hA hAA (by linarith)).trans (frac_mono hA (by linarith) (by linarith)))

/-- `z - 1/z ≤ T(z)` for `1 ≤ z ≤ 13/5`, `1/2 ≤ A ≤ 1/2 + 10⁻⁴` (checked on a grid). -/
theorem sub_inv_le_Tz {A z : ℝ} (hA : 1 / 2 ≤ A) (hA2 : A ≤ 1 / 2 + 1 / 10000) (hz : 1 ≤ z)
    (hz2 : z ≤ 13 / 5) : z - 1 / z ≤ Tz A z := by
  have hmono : ∀ z₀ z₁ : ℝ, 1 ≤ z₀ → z₀ ≤ z → z ≤ z₁ →
      z₁ - 1 / z₁ ≤ Tz (1 / 2 + 1 / 10000) z₀ → z - 1 / z ≤ Tz A z := by
    intro z₀ z₁ h0 h1 h2 h3
    have hz0 : 0 < z := by linarith
    have : z - 1 / z ≤ z₁ - 1 / z₁ := by
      have : 1 / z₁ ≤ 1 / z := one_div_le_one_div_of_le hz0 h2
      linarith
    linarith [Tz_mono (by linarith : (0 : ℝ) ≤ A) hA2 h0 h1]
  rcases le_or_gt z (5 / 4) with h | h
  · exact hmono 1 (5 / 4) le_rfl hz h (by unfold Tz; norm_num)
  rcases le_or_gt z (3 / 2) with h' | h'
  · exact hmono (5 / 4) (3 / 2) (by norm_num) h.le h' (by unfold Tz; norm_num)
  rcases le_or_gt z (7 / 4) with h | h
  · exact hmono (3 / 2) (7 / 4) (by norm_num) h'.le h (by unfold Tz; norm_num)
  rcases le_or_gt z 2 with h' | h'
  · exact hmono (7 / 4) 2 (by norm_num) h.le h' (by unfold Tz; norm_num)
  rcases le_or_gt z (9 / 4) with h | h
  · exact hmono 2 (9 / 4) (by norm_num) h'.le h (by unfold Tz; norm_num)
  rcases le_or_gt z (19 / 8) with h' | h'
  · exact hmono (9 / 4) (19 / 8) (by norm_num) h.le h' (by unfold Tz; norm_num)
  rcases le_or_gt z (5 / 2) with h | h
  · exact hmono (19 / 8) (5 / 2) (by norm_num) h'.le h (by unfold Tz; norm_num)
  · exact hmono (5 / 2) (13 / 5) (by norm_num) h.le hz2 (by unfold Tz; norm_num)

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/SecondChoice.lean ====

/-!
# The second choice of parameters [H, §6.3.2]: re-approximation and case split

For `q > y = x^{1/3}/6`, [H] re-approximates `2α` with a smaller `Q₀` (we take `Q₀ ≥ 3.5x/U`, see
`NOTES.md`). With `a'/q'` the new approximation, either
* (a) `q' > y`, or
* (b) `q' ≤ y`, `|δ'| > 8` and `|δ'|q' > 8y`, or
* (c) `q' ≤ y` and `|δ'| ≤ 8y/q'` (the case [H] overlooks): then `a'/q'` is also an approximation
  for `Q = (3/4)x^{2/3}`, and the coexistence with `a/q` (`q > y`) forces `δ₀'q' ≥ 2y(1 - y/Q)`.

* `exists_approx2`: Dirichlet's approximation theorem in the form `Approx2`;
* `approx_gap`: two approximations with different denominators are `1/qq'` apart;
* **`second_case_split`**.
-/

open Real

namespace TernaryGoldbach.MinorArcs

/-- Dirichlet: for `Q ≥ 1` there is an approximation `2α = a/q + δ/x (mod 1)` with `q ≤ Q`,
`|δ/x| ≤ 1/qQ`. -/
theorem exists_approx2 (α : ℝ) {x : ℝ} (hx : 0 < x) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ (δ : ℝ) (a : ℤ) (q : ℕ), Approx2 α x δ a q Q := by
  set n := ⌊Q⌋₊
  have hn : 0 < n := Nat.floor_pos.2 hQ
  obtain ⟨r, hr, hrden⟩ := Real.exists_rat_abs_sub_le_and_den_le (2 * α) hn
  have hq1 : 1 ≤ r.den := r.den_pos
  have hq0 : (0 : ℝ) < r.den := by exact_mod_cast hq1
  have hcast : (r : ℝ) = r.num / r.den := Rat.cast_def r
  refine ⟨x * (2 * α - r.num / r.den), r.num, r.den, hq1, ?_, ⟨0, ?_⟩, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]; exact r.reduced
  · field_simp; push_cast; ring
  · rw [mul_div_cancel_left₀ _ hx.ne', ← hcast]
    refine hr.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm (r.den : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one Q).le hq0.le
  · exact le_trans (by exact_mod_cast hrden) (Nat.floor_le (by linarith))

/-- Two approximations of `2α` with different denominators: `1/qq' ≤ |δ/x - δ'/x|`. -/
theorem approx_gap {α x δ δ' Q Q' : ℝ} {a a' : ℤ} {q q' : ℕ} (h : Approx2 α x δ a q Q)
    (h' : Approx2 α x δ' a' q' Q') (hne : q ≠ q') :
    1 / ((q : ℝ) * q') ≤ |δ / x - δ' / x| := by
  obtain ⟨hq, hcop, ⟨k, hk⟩, -, -⟩ := h
  obtain ⟨hq', hcop', ⟨k', hk'⟩, -, -⟩ := h'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  set N : ℤ := a' * q - a * q' + (k' - k) * q * q'
  have hN : N ≠ 0 := by
    intro hN0
    have h1 : (q : ℤ) ∣ q' := by
      have : (q : ℤ) ∣ a * q' := ⟨a' + (k' - k) * q', by
        have : a' * q - a * q' + (k' - k) * q * q' = 0 := hN0
        linear_combination -this⟩
      exact hcop.symm.dvd_of_dvd_mul_left this
    have h2 : (q' : ℤ) ∣ q := by
      have : (q' : ℤ) ∣ a' * q := ⟨a + (k - k') * q, by
        have : a' * q - a * q' + (k' - k) * q * q' = 0 := hN0
        linear_combination this⟩
      exact hcop'.symm.dvd_of_dvd_mul_left this
    exact hne (by exact_mod_cast Int.dvd_antisymm (by positivity) (by positivity) h1 h2)
  have e : δ / x - δ' / x = (N : ℝ) / (q * q') := by
    simp only [N]; push_cast
    field_simp
    have := congrArg (· * ((q : ℝ) * q')) (hk.symm.trans hk')
    field_simp at this
    linear_combination this
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.one_le_abs hN

/-- **The case split of [H, §6.3.2]**, corrected. Here `x = T³`, `y = T/6`, `Q = (3/4)T²`; `a/q`
is the given approximation (`q > y`) and `a'/q'` the new one (any `Q₀`). -/
theorem second_case_split {α T δ δ' Q₀ : ℝ} {a a' : ℤ} {q q' : ℕ} (hT : 1 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hq : T / 6 < q)
    (h' : Approx2 α (T ^ 3) δ' a' q' Q₀) :
    T / 6 < q' ∨ ((q' : ℝ) ≤ T / 6 ∧ 8 < |δ'| ∧ 8 * (T / 6) < |δ'| * q') ∨
      ((q' : ℝ) ≤ T / 6 ∧ Approx2 α (T ^ 3) δ' a' q' (3 / 4 * T ^ 2) ∧
        2 * (T / 6) * (1 - (T / 6) / (3 / 4 * T ^ 2)) ≤ |δ'| * q' / 4) := by
  rcases lt_or_ge (T / 6) (q' : ℝ) with h1 | h1
  · exact Or.inl h1
  right
  have hT0 : 0 < T := by linarith
  have hx : 0 < T ^ 3 := by positivity
  obtain ⟨hq'1, hcop', hk', hδQ₀, hqQ₀⟩ := h'
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast hq'1
  rcases lt_or_ge (8 * (T / 6)) (|δ'| * q') with h2 | h2
  · left
    refine ⟨h1, ?_, h2⟩
    by_contra h3; push Not at h3
    have : |δ'| * q' ≤ 8 * (T / 6) := mul_le_mul h3 h1 hq'0.le (by norm_num)
    linarith
  right
  have happ : Approx2 α (T ^ 3) δ' a' q' (3 / 4 * T ^ 2) := by
    refine ⟨hq'1, hcop', hk', ?_, by nlinarith⟩
    rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity)]
    have : |δ'| * q' * (3 / 4 * T ^ 2) ≤ 8 * (T / 6) * (3 / 4 * T ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have e : 8 * (T / 6) * (3 / 4 * T ^ 2) = 1 * T ^ 3 := by ring
    linarith [show |δ'| * (q' * (3 / 4 * T ^ 2)) = |δ'| * q' * (3 / 4 * T ^ 2) by ring]
  refine ⟨h1, happ, ?_⟩
  -- The gap between the two approximations.
  have hne : q ≠ q' := by
    intro he; rw [he] at hq; linarith
  have hgap := approx_gap h happ hne
  obtain ⟨hq1, -, -, hδQ, hqQ⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  set Q := 3 / 4 * T ^ 2
  have hQ0 : 0 < Q := by positivity
  have htri : |δ / T ^ 3 - δ' / T ^ 3| ≤ 1 / (q * Q) + |δ'| / T ^ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div (δ') _, abs_of_pos hx]; linarith
  -- `1/(q q') - 1/(q Q) ≤ |δ'|/T³`, then multiply by `q' Q`... and use `q ≤ Q`.
  have key : 1 / ((q : ℝ) * q') - 1 / (q * Q) ≤ |δ'| / T ^ 3 := by linarith
  have e1 : 1 / ((q : ℝ) * q') - 1 / (q * Q) = (Q - q') / (q * q' * Q) := by
    field_simp
  rw [e1] at key
  have hQq' : (q' : ℝ) ≤ Q := by simp only [Q]; nlinarith
  have k2 : (Q - q') / (Q * q' * Q) ≤ (Q - q') / (q * q' * Q) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqQ hq'0.le) hQ0.le
  have k3 : (Q - q') / (Q * q' * Q) ≤ |δ'| / T ^ 3 := k2.trans key
  rw [div_le_div_iff₀ (by positivity) hx] at k3
  -- `(Q - q') T³ ≤ |δ'| q' Q²`, and `T³ = (8T/6) Q`.
  have hT3 : T ^ 3 = 8 * (T / 6) * Q := by simp only [Q]; ring
  rw [hT3] at k3
  have k4 : 8 * (T / 6) * (Q - q') ≤ |δ'| * q' * Q := by
    have : (Q - q') * (8 * (T / 6) * Q) = 8 * (T / 6) * (Q - q') * Q := by ring
    rw [this] at k3
    have : |δ'| * (Q * q' * Q) = |δ'| * q' * Q * Q := by ring
    rw [this] at k3
    exact le_of_mul_le_mul_right k3 hQ0
  have k5 : 8 * (T / 6) * (Q - T / 6) ≤ 8 * (T / 6) * (Q - q') :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have : 2 * (T / 6) * (1 - T / 6 / Q) = 8 * (T / 6) * (Q - T / 6) / Q / 4 := by
    field_simp; ring
  rw [this, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeI2Proof.lean ====

/-!
# Proof of [H, Lemma 4.2.4] (the Type I sum with `Λ(v) μ(u)`; `η = η₂`)
-/

open Real Finset
open ArithmeticFunction (moebius vonMangoldt)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (eta2)

/-- `c(a) = ∑_{v | a, v ≤ V, a/v ≤ U} Λ(v) μ(a/v)` [H, (4.53)]. -/
noncomputable def coefI2 (U V : ℝ) (a : ℕ) : ℝ :=
  ∑ v ∈ a.divisors, if (v : ℝ) ≤ V ∧ ((a / v : ℕ) : ℝ) ≤ U then (Λ v : ℝ) * (μ (a / v) : ℝ) else 0

/-- `|c(a)| ≤ log a` [H, p. 73]. -/
theorem abs_coefI2_le (U V : ℝ) (a : ℕ) : |coefI2 U V a| ≤ Real.log a := by
  rw [coefI2, ← ArithmeticFunction.vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  split_ifs
  · rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have : |(μ (a / v) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := v), abs_nonneg ((μ (a / v) : ℝ))]
  · rw [abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg

/-- `typeI2` grouped by `a = uv`: `∑_{a ≤ ⌊U⌋⌊V⌋, a odd} c(a) T_{a,∘}(α)`. -/
theorem typeI2_eq {α x : ℝ} (hx : 0 < x) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    typeI2 α x U V = ∑ a ∈ Icc 1 (⌊V⌋₊ * ⌊U⌋₊),
      if Odd a then (coefI2 U V a : ℂ) * Todd α x a else 0 := by
  set NU := ⌊U⌋₊
  set NV := ⌊V⌋₊
  -- Step 1: the inner sums are `T_{vu,∘}`.
  have h1 : typeI2 α x U V = ∑ p ∈ Icc 1 NV ×ˢ Icc 1 NU,
      if Odd p.1 ∧ Odd p.2 then ((Λ p.1 : ℝ) * (μ p.2 : ℝ) : ℂ) * Todd α x (p.1 * p.2) else 0 := by
    rw [typeI2, sum_product]
    refine sum_congr rfl fun v hv => ?_
    by_cases hvo : Odd v
    · rw [if_pos hvo, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      by_cases huo : Odd u
      · rw [if_pos huo, if_pos ⟨hvo, huo⟩]
        have hvu : 1 ≤ v * u := Nat.one_le_iff_ne_zero.2
          (Nat.mul_ne_zero (by have := (mem_Icc.1 hv).1; omega) (by have := (mem_Icc.1 hu).1; omega))
        rw [← inner_eq_Todd hx hvu]
        push_cast
        simp only [mul_assoc]
      · rw [if_neg huo, if_neg (fun h => huo h.2), mul_zero]
    · rw [if_neg hvo]
      exact (sum_eq_zero fun u _ => by rw [if_neg (fun h => hvo h.1)]).symm
  rw [h1]
  -- Step 2: group by `a = vu`.
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 (NV * NU)) (g := fun p : ℕ × ℕ => p.1 * p.2)
    (fun p hp => by
      simp only [mem_product, mem_Icc] at hp ⊢
      exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
        Nat.mul_le_mul hp.1.2 hp.2.2⟩)]
  refine sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (mem_Icc.1 ha).1
  -- The fibre over `a`, matched with the divisors `v` of `a` with `v ≤ V`, `a/v ≤ U`.
  have hfib : ∑ p ∈ (Icc 1 NV ×ˢ Icc 1 NU).filter (fun p : ℕ × ℕ => p.1 * p.2 = a),
      (if Odd p.1 ∧ Odd p.2 then ((Λ p.1 : ℝ) * (μ p.2 : ℝ) : ℂ) * Todd α x (p.1 * p.2) else 0) =
      ∑ v ∈ a.divisors.filter (fun v : ℕ => (v : ℝ) ≤ V ∧ ((a / v : ℕ) : ℝ) ≤ U),
        (if Odd a then ((Λ v : ℝ) * (μ (a / v) : ℝ) : ℂ) * Todd α x a else 0) := by
    refine sum_nbij' (fun p => p.1) (fun v => (v, a / v)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      have hdiv : a / p.1 = p.2 := by rw [← h5]; exact Nat.mul_div_cancel_left _ (by omega)
      simp only [mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨p.2, h5.symm⟩, by omega⟩, (Nat.le_floor_iff hV).1 h2, ?_⟩
      rw [hdiv]; exact (Nat.le_floor_iff hU).1 h4
    · intro v hv
      simp only [mem_filter, Nat.mem_divisors] at hv
      obtain ⟨⟨hva, ha0⟩, h1, h2⟩ := hv
      have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hva (by omega)
      have hav : v * (a / v) = a := Nat.mul_div_cancel' hva
      simp only [mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨hv1, Nat.le_floor h1⟩, ?_, Nat.le_floor h2⟩, hav⟩
      rcases Nat.eq_zero_or_pos (a / v) with h | h
      · rw [h, mul_zero] at hav; omega
      · exact h
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨h1, _⟩, _⟩, h5⟩ := hp
      have hdiv : a / p.1 = p.2 := by rw [← h5]; exact Nat.mul_div_cancel_left _ (by omega)
      ext <;> simp [hdiv]
    · intro v _; rfl
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨h1, _⟩, _⟩, h5⟩ := hp
      have hdiv : a / p.1 = p.2 := by rw [← h5]; exact Nat.mul_div_cancel_left _ (by omega)
      have hodd : Odd p.1 ∧ Odd p.2 ↔ Odd a := by rw [← h5, Nat.odd_mul]
      simp only [hdiv, h5]
      by_cases ho : Odd a
      · rw [if_pos (hodd.2 ho), if_pos ho]
      · rw [if_neg (fun h => ho (hodd.1 h)), if_neg ho]
  rw [hfib, coefI2, sum_filter]
  by_cases ho : Odd a
  · rw [if_pos ho, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  · rw [if_neg ho]
    exact sum_eq_zero fun v _ => by split_ifs <;> rfl


/-- `∑_{u ≤ R, u odd, q' | u} f(u) = ∑_{w ≤ R/q', q'w odd} f(q'w)`. -/
theorem sum_dvd_reindex {q' : ℕ} (hq' : 1 ≤ q') (R : ℝ) (hR : 0 ≤ R) (f : ℕ → ℝ) :
    ∑ u ∈ Icc 1 ⌊R⌋₊, (if Odd u ∧ q' ∣ u then f u else 0) =
      ∑ w ∈ Icc 1 ⌊R / q'⌋₊, (if Odd (q' * w) then f (q' * w) else 0) := by
  have hq0 : (0 : ℝ) < q' := by exact_mod_cast hq'
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun u => u / q') (fun w => q' * w) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_Icc] at hu ⊢
    obtain ⟨⟨h1, h2⟩, hodd, ⟨t, rfl⟩⟩ := hu
    rw [Nat.mul_div_cancel_left t (by omega)]
    refine ⟨⟨?_, ?_⟩, hodd⟩
    · rcases Nat.eq_zero_or_pos t with h | h
      · subst h; simp at h1
      · exact h
    · apply Nat.le_floor
      rw [le_div_iff₀ hq0]
      have : ((q' * t : ℕ) : ℝ) ≤ R := (Nat.le_floor_iff hR).1 h2
      push_cast at this; linarith
  · intro w hw
    simp only [mem_filter, mem_Icc] at hw ⊢
    obtain ⟨⟨h1, h2⟩, hodd⟩ := hw
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩, hodd,
      ⟨w, rfl⟩⟩
    apply Nat.le_floor
    have := (Nat.le_floor_iff (by positivity)).1 h2
    rw [le_div_iff₀ hq0] at this
    push_cast; linarith
  · intro u hu
    simp only [mem_filter] at hu
    exact Nat.mul_div_cancel' hu.2.2
  · intro w _; exact Nat.mul_div_cancel_left w (by omega)
  · intro u hu
    simp only [mem_filter] at hu
    rw [Nat.mul_div_cancel' hu.2.2]

/-- [H, p. 72]: for `q'` odd, `|∑_{u ≤ R, u odd, q' | u} μ(u)/u| ≤ 1/q'` (by (2.20)). -/
theorem abs_sum_moebius_odd_dvd_le {q' : ℕ} (hq' : Odd q') (R : ℝ) (hR : 0 ≤ R) :
    |∑ u ∈ Icc 1 ⌊R⌋₊, (if Odd u ∧ q' ∣ u then (μ u : ℝ) / u else 0)| ≤ 1 / q' := by
  have hq1 : 1 ≤ q' := hq'.pos
  have hq0 : (0 : ℝ) < q' := by exact_mod_cast hq1
  rw [sum_dvd_reindex hq1 R hR]
  have hodd : ∀ w, Odd (q' * w) ↔ Odd w := fun w => by
    rw [Nat.odd_mul]; exact ⟨fun h => h.2, fun h => ⟨hq', h⟩⟩
  have hterm : ∀ w ∈ Icc 1 ⌊R / q'⌋₊, (if Odd (q' * w) then (μ (q' * w) : ℝ) / ((q' * w : ℕ) : ℝ) else 0) =
      (1 / q') * ((μ q' : ℝ) * (if Nat.Coprime w (2 * q') then (μ w : ℝ) / w * 1 else 0)) := by
    intro w hw
    have hw1 : (0 : ℝ) < w := by exact_mod_cast (mem_Icc.1 hw).1
    rw [← moebius_odd_term hq' w]
    by_cases ho : Odd w
    · rw [if_pos ((hodd w).2 ho), if_pos ho]; push_cast; field_simp
    · rw [if_neg (fun h => ho ((hodd w).1 h)), if_neg ho, mul_zero]
  rw [sum_congr rfl hterm, ← mul_sum, ← mul_sum, abs_mul, abs_mul, abs_of_pos (by positivity)]
  have h1 : |(μ q' : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 := Prelim.abs_sum_moebius_div_coprime_le_one (R / q') (q := 2 * q') (by omega)
  simp only [mul_one] at h2 ⊢
  calc 1 / (q' : ℝ) * (|(μ q' : ℝ)| * |∑ w ∈ Icc 1 ⌊R / q'⌋₊,
        (if Nat.Coprime w (2 * q') then (μ w : ℝ) / w else 0)|) ≤ 1 / q' * (1 * 1) := by gcongr
    _ = 1 / q' := by ring

/-- `gcd(q, p^k) = p^{min(v_p(q), k)}`. -/
theorem gcd_prime_pow {p k q : ℕ} (hp : p.Prime) (hq : q ≠ 0) :
    Nat.gcd q (p ^ k) = p ^ min (q.factorization p) k := by
  obtain ⟨i, hik, hi⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right q (p ^ k))
  rw [hi]
  congr 1
  have h1 : i ≤ q.factorization p :=
    (hp.pow_dvd_iff_le_factorization hq).1 (hi ▸ Nat.gcd_dvd_left q (p ^ k))
  have h2 : p ^ min (q.factorization p) k ∣ Nat.gcd q (p ^ k) :=
    Nat.dvd_gcd ((pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd q p))
      (pow_dvd_pow p (min_le_right _ _))
  rw [hi] at h2
  have h3 : min (q.factorization p) k ≤ i := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h2
  exact le_antisymm (le_min h1 hik) h3

/-- For a prime power `v = p^k` not dividing `q`: `v/gcd(q,v) = p^{k - v_p(q)}` with `k > v_p(q)`. -/
theorem div_gcd_of_prime_pow {p k q : ℕ} (hp : p.Prime) (hq : q ≠ 0) (hndvd : ¬ p ^ k ∣ q) :
    q.factorization p < k ∧ p ^ k / Nat.gcd q (p ^ k) = p ^ (k - q.factorization p) := by
  have hlt : q.factorization p < k := by
    by_contra h; push Not at h
    exact hndvd ((hp.pow_dvd_iff_le_factorization hq).2 h)
  refine ⟨hlt, ?_⟩
  rw [gcd_prime_pow hp hq, min_eq_left hlt.le, Nat.pow_div hlt.le hp.pos]

/-- `Λ(v) gcd(q,v)/v ≤ [v | q] Λ(v) + [v ∤ q] Λ(v/gcd(q,v))/(v/gcd(q,v))`, with equality. -/
theorem vonMangoldt_gcd_term (q v : ℕ) (hq : q ≠ 0) (hv : v ≠ 0) :
    (Λ v : ℝ) * Nat.gcd q v / v =
      (if v ∣ q then (Λ v : ℝ) else 0) +
        (if ¬ v ∣ q ∧ IsPrimePow v then
          (Λ (v / Nat.gcd q v) : ℝ) / ((v / Nat.gcd q v : ℕ) : ℝ) else 0) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero hv
  by_cases hd : v ∣ q
  · rw [if_pos hd, if_neg (fun h => h.1 hd), add_zero, Nat.gcd_eq_right hd]
    field_simp
  · rw [if_neg hd, zero_add]
    by_cases hpp : IsPrimePow v
    · rw [if_pos ⟨hd, hpp⟩]
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff v).1 hpp
      obtain ⟨hlt, hdiv⟩ := div_gcd_of_prime_pow hp hq hd
      rw [hdiv, gcd_prime_pow hp hq, min_eq_left hlt.le,
        ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
        ArithmeticFunction.vonMangoldt_apply_pow (by omega)]
      push_cast
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      rw [show k = (k - q.factorization p) + q.factorization p by omega, pow_add]
      simp only [Nat.add_sub_cancel]
      field_simp
    · rw [if_neg (fun h => hpp h.2), (ArithmeticFunction.vonMangoldt_eq_zero_iff).2 hpp]
      simp

/-- `v ↦ v/gcd(q,v)` is injective on prime powers not dividing `q`. -/
theorem injOn_div_gcd (q : ℕ) (hq : q ≠ 0) (S : Finset ℕ) :
    Set.InjOn (fun v => v / Nat.gcd q v) ↑(S.filter (fun v => ¬ v ∣ q ∧ IsPrimePow v)) := by
  intro v hv v' hv' heq
  simp only [coe_filter, Set.mem_ofPred_eq] at hv hv'
  obtain ⟨_, hd, hpp⟩ := hv
  obtain ⟨_, hd', hpp'⟩ := hv'
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff v).1 hpp
  obtain ⟨p', k', hp', hk', rfl⟩ := (isPrimePow_nat_iff v').1 hpp'
  obtain ⟨hlt, hdiv⟩ := div_gcd_of_prime_pow hp hq hd
  obtain ⟨hlt', hdiv'⟩ := div_gcd_of_prime_pow hp' hq hd'
  simp only at heq
  rw [hdiv, hdiv'] at heq
  have hpp' : p = p' := by
    have : p ∣ p' ^ (k' - q.factorization p') := by
      rw [← heq]; exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hp hp').1 (hp.dvd_of_dvd_pow this)
  subst hpp'
  have : k - q.factorization p = k' - q.factorization p :=
    Nat.pow_right_injective hp.two_le heq
  congr 1; omega

variable [Fact TernaryGoldbach.PlattGRH] in
/-- [H, p. 72]: `∑_{v ≤ V} Λ(v) gcd(q,v)/v ≤ log q + log V` (with (2.12)). -/
theorem sum_vonMangoldt_gcd_le {q : ℕ} (hq : 1 ≤ q) {V : ℝ} (hV : 1 ≤ V) :
    ∑ v ∈ Icc 1 ⌊V⌋₊, (Λ v : ℝ) * Nat.gcd q v / v ≤ Real.log q + Real.log V := by
  have hq0 : q ≠ 0 := by omega
  set S := Icc 1 ⌊V⌋₊
  rw [sum_congr rfl fun v hv => vonMangoldt_gcd_term q v hq0 (by have := (mem_Icc.1 hv).1; omega),
    sum_add_distrib]
  refine add_le_add ?_ ?_
  · -- `∑_{v | q} Λ(v) ≤ log q`.
    rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    intro v hv
    simp only [mem_filter] at hv
    exact Nat.mem_divisors.2 ⟨hv.2, hq0⟩
  · rw [← sum_filter, ← sum_image (f := fun w => (Λ w : ℝ) / w) (injOn_div_gcd q hq0 S)]
    refine le_trans ?_ (Helfgott.sum_vonMangoldt_div_le_log V hV)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    intro w hw
    simp only [mem_image, mem_filter, S, mem_Icc] at hw
    obtain ⟨v, ⟨⟨hv1, hvV⟩, hd, hpp⟩, rfl⟩ := hw
    simp only [mem_Icc]
    have hg : 0 < Nat.gcd q v := Nat.gcd_pos_of_pos_left v (by omega)
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right q v)) hg
    · exact (Nat.div_le_self v _).trans hvV


/-- Sums over pairs `(v, u)`, `v ≤ V`, `u ≤ U`, regrouped by `a = vu`. -/
theorem sum_pairs_eq_sum_divisors {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (g : ℕ → ℕ → ℝ) :
    ∑ p ∈ Icc 1 ⌊V⌋₊ ×ˢ Icc 1 ⌊U⌋₊, g p.1 p.2 = ∑ a ∈ Icc 1 (⌊V⌋₊ * ⌊U⌋₊),
      ∑ v ∈ a.divisors, (if (v : ℝ) ≤ V ∧ ((a / v : ℕ) : ℝ) ≤ U then g v (a / v) else 0) := by
  set NU := ⌊U⌋₊
  set NV := ⌊V⌋₊
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 (NV * NU)) (g := fun p : ℕ × ℕ => p.1 * p.2)
    (fun p hp => by
      simp only [mem_product, mem_Icc] at hp ⊢
      exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
        Nat.mul_le_mul hp.1.2 hp.2.2⟩)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter]
  refine sum_nbij' (fun p => p.1) (fun v => (v, a / v)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
    have hdiv : a / p.1 = p.2 := by rw [← h5]; exact Nat.mul_div_cancel_left _ (by omega)
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨p.2, h5.symm⟩, by
      intro ha; rw [ha] at h5; rcases Nat.mul_eq_zero.1 h5 with h | h <;> omega⟩,
      (Nat.le_floor_iff hV).1 h2, ?_⟩
    rw [hdiv]; exact (Nat.le_floor_iff hU).1 h4
  · intro v hv
    simp only [mem_filter, Nat.mem_divisors] at hv
    obtain ⟨⟨hva, ha0⟩, h1, h2⟩ := hv
    have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hva (Nat.pos_of_ne_zero ha0)
    have hav : v * (a / v) = a := Nat.mul_div_cancel' hva
    simp only [mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨hv1, Nat.le_floor h1⟩, ?_, Nat.le_floor h2⟩, hav⟩
    rcases Nat.eq_zero_or_pos (a / v) with h | h
    · rw [h, mul_zero] at hav; omega
    · exact h
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨h1, _⟩, _⟩, h5⟩ := hp
    have hdiv : a / p.1 = p.2 := by rw [← h5]; exact Nat.mul_div_cancel_left _ (by omega)
    ext <;> simp [hdiv]
  · intro v _; rfl
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨h1, _⟩, _⟩, h5⟩ := hp
    have hdiv : a / p.1 = p.2 := by rw [← h5]; exact Nat.mul_div_cancel_left _ (by omega)
    simp only [hdiv]

/-- `c(a) = 0` for `a > ⌊V⌋⌊U⌋`. -/
theorem coefI2_eq_zero_of_gt {U V : ℝ} (_hU : 0 ≤ U) (_hV : 0 ≤ V) {a : ℕ}
    (ha : ⌊V⌋₊ * ⌊U⌋₊ < a) : coefI2 U V a = 0 := by
  refine sum_eq_zero fun v hv => ?_
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have hva : v ∣ a := (Nat.mem_divisors.1 hv).1
  have : v * (a / v) ≤ ⌊V⌋₊ * ⌊U⌋₊ := Nat.mul_le_mul (Nat.le_floor h1) (Nat.le_floor h2)
  rw [Nat.mul_div_cancel' hva] at this; omega

/-- `∑_{a ≤ N} [P a] c(a) f(a) = ∑_{v ≤ V, u ≤ U} [P(vu)] Λ(v) μ(u) f(vu)` for `N ≥ ⌊V⌋⌊U⌋`. -/
theorem sum_coefI2_eq {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℝ) {N : ℕ} (hN : ⌊V⌋₊ * ⌊U⌋₊ ≤ N) :
    ∑ a ∈ Icc 1 N, (if P a then coefI2 U V a * f a else 0) =
      ∑ p ∈ Icc 1 ⌊V⌋₊ ×ˢ Icc 1 ⌊U⌋₊,
        (if P (p.1 * p.2) then (Λ p.1 : ℝ) * (μ p.2 : ℝ) * f (p.1 * p.2) else 0) := by
  rw [sum_pairs_eq_sum_divisors hU hV (fun v u =>
    if P (v * u) then (Λ v : ℝ) * (μ u : ℝ) * f (v * u) else 0)]
  have hsub : Icc 1 (⌊V⌋₊ * ⌊U⌋₊) ⊆ Icc 1 N := Icc_subset_Icc le_rfl hN
  rw [← sum_subset hsub (fun a ha hna => by
    rw [coefI2_eq_zero_of_gt hU hV (by simp only [mem_Icc] at ha hna; omega)]; simp)]
  refine sum_congr rfl fun a _ => ?_
  rw [coefI2]
  split_ifs with hP
  · rw [sum_mul]
    refine sum_congr rfl fun v hv => ?_
    have hva : v * (a / v) = a := Nat.mul_div_cancel' (Nat.mem_divisors.1 hv).1
    rw [hva, if_pos hP]
    split_ifs <;> ring
  · refine (sum_eq_zero fun v hv => ?_).symm
    have hva : v * (a / v) = a := Nat.mul_div_cancel' (Nat.mem_divisors.1 hv).1
    rw [hva, if_neg hP]; split_ifs <;> rfl


/-- `q | vu ⟺ q/gcd(q,v) | u`. -/
theorem dvd_mul_iff_div_gcd {q v u : ℕ} (hq : 0 < q) :
    q ∣ v * u ↔ q / Nat.gcd q v ∣ u := by
  have hg : 0 < Nat.gcd q v := Nat.gcd_pos_of_pos_left v hq
  set g := Nat.gcd q v with hgdef
  obtain ⟨q₁, hq₁⟩ := Nat.gcd_dvd_left q v
  obtain ⟨v₁, hv₁⟩ := Nat.gcd_dvd_right q v
  have hq1eq : q / g = q₁ := by
    have : q / g = g * q₁ / g := congrArg (· / g) hq₁
    rw [this, Nat.mul_div_cancel_left _ hg]
  have hv1eq : v / g = v₁ := by
    have : v / g = g * v₁ / g := congrArg (· / g) hv₁
    rw [this, Nat.mul_div_cancel_left _ hg]
  have hcop : Nat.Coprime q₁ v₁ := by
    have := Nat.coprime_div_gcd_div_gcd (m := q) (n := v) hg
    rwa [← hgdef, hq1eq, hv1eq] at this
  rw [hq1eq]
  have e : (q ∣ v * u) = (g * q₁ ∣ g * (v₁ * u)) := by
    rw [← mul_assoc, ← hq₁, ← hv₁]
  rw [e]
  constructor
  · intro h
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg h)
  · intro h
    exact Nat.mul_dvd_mul_left _ (Dvd.dvd.mul_left h _)

variable [Fact TernaryGoldbach.PlattGRH] in
/-- **[H, p. 72]**: `|∑_{a ≤ M, a odd, q | a} c(a)/a| ≤ (log q + log V)/q` for `q` odd. -/
theorem abs_sum_coefI2_div_le {U V M : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (_hM : 0 ≤ M) {q : ℕ}
    (hq : Odd q) :
    |∑ a ∈ Icc 1 ⌊M⌋₊, (if Odd a ∧ q ∣ a then coefI2 U V a * (1 / a) else 0)| ≤
      (Real.log q + Real.log V) / q := by
  have hq1 : 1 ≤ q := hq.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  set NV := ⌊V⌋₊
  set NU := ⌊U⌋₊
  set NM := ⌊M⌋₊
  set N := max NM (NV * NU)
  -- Extend the range to `N ≥ ⌊V⌋⌊U⌋`.
  have hext : ∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then coefI2 U V a * (1 / a) else 0) =
      ∑ a ∈ Icc 1 N, (if (Odd a ∧ q ∣ a) ∧ a ≤ NM then coefI2 U V a * (1 / a) else 0) := by
    rw [← sum_subset (Icc_subset_Icc le_rfl (le_max_left _ _) : Icc 1 NM ⊆ Icc 1 N)
      (fun a ha hna => by
        simp only [mem_Icc] at ha hna
        rw [if_neg (fun h => by omega)])]
    refine sum_congr rfl fun a ha => ?_
    have : a ≤ NM := (mem_Icc.1 ha).2
    by_cases h : Odd a ∧ q ∣ a
    · rw [if_pos h, if_pos ⟨h, this⟩]
    · rw [if_neg h, if_neg (fun h' => h h'.1)]
  rw [hext, sum_coefI2_eq (by linarith) (by linarith) _ _ (le_max_right _ _), sum_product]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  -- Each `v`.
  have hv : ∀ v ∈ Icc 1 NV, |∑ u ∈ Icc 1 NU, (if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then
      (Λ v : ℝ) * (μ u : ℝ) * (1 / ((v * u : ℕ) : ℝ)) else 0)| ≤
      (Λ v : ℝ) * Nat.gcd q v / v * (1 / q) := by
    intro v hv
    have hv1 : 1 ≤ v := (mem_Icc.1 hv).1
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hv1
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := v)
    have hgpos : (0 : ℝ) < Nat.gcd q v := by exact_mod_cast Nat.gcd_pos_of_pos_left v (by omega)
    have hRHS : 0 ≤ (Λ v : ℝ) * Nat.gcd q v / v * (1 / q) := by positivity
    rcases Nat.even_or_odd v with hve | hvo
    · rw [sum_eq_zero fun u _ => by
        rw [if_neg]; rintro ⟨⟨ho, _⟩, _⟩
        exact (Nat.not_odd_iff_even.2 (hve.mul_right u)) ho]
      simpa using hRHS
    set q' := q / Nat.gcd q v
    have hq'odd : Odd q' := Odd.of_dvd_nat hq (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q v))
    have hq'eq : (q' : ℝ) = q / Nat.gcd q v := by
      simp only [q']; rw [Nat.cast_div (Nat.gcd_dvd_left q v) hgpos.ne']
    -- Rewrite the `u`-sum.
    have hrw : ∑ u ∈ Icc 1 NU, (if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then
        (Λ v : ℝ) * (μ u : ℝ) * (1 / ((v * u : ℕ) : ℝ)) else 0) =
        (Λ v : ℝ) / v * ∑ u ∈ Icc 1 (min NU (NM / v)),
          (if Odd u ∧ q' ∣ u then (μ u : ℝ) / u else 0) := by
      rw [mul_sum]
      rw [← sum_subset (Icc_subset_Icc le_rfl (min_le_left _ _) : Icc 1 (min NU (NM / v)) ⊆ Icc 1 NU)
        (fun u hu hnu => by
          rw [if_neg]
          rintro ⟨_, hle⟩
          simp only [mem_Icc] at hu hnu
          have : u ≤ NM / v := (Nat.le_div_iff_mul_le hv1).2 (by rw [mul_comm]; exact hle)
          omega)]
      refine sum_congr rfl fun u hu => ?_
      have hule : u ≤ NM / v := (mem_Icc.1 hu).2.trans (min_le_right _ _)
      have hvu : v * u ≤ NM := by
        have := (Nat.le_div_iff_mul_le hv1).1 hule; rw [mul_comm]; exact this
      have hodd : Odd (v * u) ↔ Odd u := by
        rw [Nat.odd_mul]; exact ⟨fun h => h.2, fun h => ⟨hvo, h⟩⟩
      have hdvd := dvd_mul_iff_div_gcd (q := q) (v := v) (u := u) (by omega)
      by_cases h : Odd u ∧ q' ∣ u
      · rw [if_pos ⟨⟨hodd.2 h.1, hdvd.2 h.2⟩, hvu⟩, if_pos h]
        have hu0 : (0 : ℝ) < u := by exact_mod_cast (mem_Icc.1 hu).1
        push_cast; field_simp
      · rw [if_neg (fun h' => h ⟨hodd.1 h'.1.1, hdvd.1 h'.1.2⟩), if_neg h, mul_zero]
    rw [hrw, abs_mul, abs_of_nonneg (by positivity)]
    have hA := abs_sum_moebius_odd_dvd_le hq'odd ((min NU (NM / v) : ℕ) : ℝ) (Nat.cast_nonneg _)
    rw [Nat.floor_natCast] at hA
    calc (Λ v : ℝ) / v * |∑ u ∈ Icc 1 (min NU (NM / v)), (if Odd u ∧ q' ∣ u then (μ u : ℝ) / u else 0)|
        ≤ (Λ v : ℝ) / v * (1 / q') := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by rw [hq'eq]; field_simp
  refine (sum_le_sum hv).trans ?_
  rw [← sum_mul]
  have hC := sum_vonMangoldt_gcd_le hq1 hV
  calc (∑ v ∈ Icc 1 NV, (Λ v : ℝ) * Nat.gcd q v / v) * (1 / q)
      ≤ (Real.log q + Real.log V) * (1 / q) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by ring

theorem geom_sum_le_three_halves {p : ℕ} (hp : 3 ≤ p) (L : ℕ) :
    ∑ α ∈ Icc 1 L, ((p : ℝ) ^ α) ≤ 3 / 2 * (p : ℝ) ^ L := by
  induction L with
  | zero => simp; norm_num
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have : (0 : ℝ) ≤ (p : ℝ) ^ L := by positivity
    rw [pow_succ]; nlinarith [ih]

/-- **Lemma D** (cf. [H, (4.55)]): `∑_{v ≤ V, (v, q) > 1} Λ(v) v ≤ (3/2) V log q` for `q` odd. -/
theorem sum_vonMangoldt_mul_not_coprime_le {q : ℕ} (hq : Odd q) {V : ℝ} (hV : 1 ≤ V) :
    ∑ v ∈ Icc 1 ⌊V⌋₊, (if ¬ Nat.Coprime q v then (Λ v : ℝ) * v else 0) ≤
      3 / 2 * V * Real.log q := by
  have hq0 : q ≠ 0 := by have := hq.pos; omega
  set NV := ⌊V⌋₊
  have hNV : (NV : ℝ) ≤ V := Nat.floor_le (by linarith)
  have hNV0 : NV ≠ 0 := by
    have : 1 ≤ NV := Nat.le_floor (by simpa using hV); omega
  -- Only prime powers contribute.
  have h1 : ∑ v ∈ Icc 1 NV, (if ¬ Nat.Coprime q v then (Λ v : ℝ) * v else 0) =
      ∑ v ∈ (Icc 1 NV).filter (fun v => ¬ Nat.Coprime q v ∧ IsPrimePow v), (Λ v : ℝ) * v := by
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hc : Nat.Coprime q v
    · rw [if_neg (fun h => h hc), if_neg (fun h => h.1 hc)]
    · rw [if_pos hc]
      by_cases hpp : IsPrimePow v
      · rw [if_pos ⟨hc, hpp⟩]
      · rw [if_neg (fun h => hpp h.2), (ArithmeticFunction.vonMangoldt_eq_zero_iff).2 hpp]; simp
  rw [h1]
  set S := (Icc 1 NV).filter (fun v => ¬ Nat.Coprime q v ∧ IsPrimePow v)
  -- Group by the prime `p = minFac v`, which divides `q`.
  have hmaps : ∀ v ∈ S, v.minFac ∈ q.primeFactors := by
    intro v hv
    simp only [S, mem_filter] at hv
    obtain ⟨_, hc, hpp⟩ := hv
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff v).1 hpp
    rw [hp.pow_minFac hk.ne']
    obtain ⟨r, hr, hrq, hrv⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    have : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hrv)
    subst this
    exact Nat.mem_primeFactors.2 ⟨hr, hrq, hq0⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ q.primeFactors, ∑ v ∈ S with v.minFac = p, (Λ v : ℝ) * v ≤
      3 / 2 * NV * Real.log p := by
    intro p hp
    obtain ⟨hpp, hpq, _⟩ := Nat.mem_primeFactors.1 hp
    have hp3 : 3 ≤ p := by
      rcases hpp.eq_two_or_odd' with h | h
      · exfalso; subst h; exact (Nat.not_even_iff_odd.2 hq) (even_iff_two_dvd.2 hpq)
      · have := hpp.two_le; rcases h with ⟨j, hj⟩; omega
    set L := Nat.log p NV
    have hsub : S.filter (fun v => v.minFac = p) ⊆ (Icc 1 L).image (fun α => p ^ α) := by
      intro v hv
      simp only [S, mem_filter, mem_Icc] at hv
      obtain ⟨⟨⟨hv1, hvN⟩, _, hppv⟩, hmin⟩ := hv
      obtain ⟨p', k, hp', hk, rfl⟩ := (isPrimePow_nat_iff _).1 hppv
      rw [hp'.pow_minFac hk.ne'] at hmin
      subst hmin
      simp only [mem_image, mem_Icc]
      exact ⟨k, ⟨hk, Nat.le_log_of_pow_le hpp.one_lt hvN⟩, rfl⟩
    calc ∑ v ∈ S with v.minFac = p, (Λ v : ℝ) * v
        ≤ ∑ v ∈ (Icc 1 L).image (fun α => p ^ α), (Λ v : ℝ) * v :=
          sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      _ = ∑ α ∈ Icc 1 L, Real.log p * (p : ℝ) ^ α := by
          rw [sum_image (fun a _ b _ h => Nat.pow_right_injective hpp.two_le h)]
          refine sum_congr rfl fun α hα => ?_
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (mem_Icc.1 hα).1; omega),
            ArithmeticFunction.vonMangoldt_apply_prime hpp]
          push_cast; ring
      _ = Real.log p * ∑ α ∈ Icc 1 L, (p : ℝ) ^ α := by rw [mul_sum]
      _ ≤ Real.log p * (3 / 2 * (p : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_three_halves hp3 L)
            (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
      _ ≤ Real.log p * (3 / 2 * NV) := by
          have h1 : ((p ^ L : ℕ) : ℝ) ≤ NV := by exact_mod_cast Nat.pow_log_le_self p hNV0
          push_cast at h1
          have h2 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
          gcongr
      _ = _ := by ring
  refine (sum_le_sum hfib).trans ?_
  rw [← mul_sum]
  have hlog : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
    rw [← Real.log_prod (fun p hp => by
      have := (Nat.mem_primeFactors.1 hp).1.pos; positivity)]
    apply Real.log_le_log (by
      apply prod_pos; intro p hp; have := (Nat.mem_primeFactors.1 hp).1.pos; positivity)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.prod_primeFactors_dvd q)
    have h : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q := by exact_mod_cast this
    push_cast at h; exact h
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  calc 3 / 2 * (NV : ℝ) * ∑ p ∈ q.primeFactors, Real.log p ≤ 3 / 2 * (NV : ℝ) * Real.log q := by
        gcongr
    _ ≤ 3 / 2 * V * Real.log q := by gcongr


/-- [H, p. 73]: `∑_{u ≤ K, u odd, q | u} u ≤ K²/4q + 3K/4` for `q` odd. -/
theorem sum_odd_dvd_le {q : ℕ} (hq : Odd q) (K : ℕ) :
    ∑ u ∈ Icc 1 K, (if Odd u ∧ q ∣ u then (u : ℝ) else 0) ≤ (K : ℝ) ^ 2 / (4 * q) + 3 * K / 4 := by
  have hq1 : 1 ≤ q := hq.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have h := sum_dvd_reindex hq1 (K : ℝ) (Nat.cast_nonneg _) (fun u => (u : ℝ))
  rw [Nat.floor_natCast] at h
  rw [h]
  set N := ⌊(K : ℝ) / q⌋₊
  have hN : (N : ℝ) ≤ K / q := Nat.floor_le (by positivity)
  have hodd : ∀ w, Odd (q * w) ↔ Odd w := fun w => by
    rw [Nat.odd_mul]; exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
  have e : ∑ w ∈ Icc 1 N, (if Odd (q * w) then ((q * w : ℕ) : ℝ) else 0) =
      q * ∑ w ∈ Icc 1 N, (if Odd w then (w : ℝ) else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun w _ => ?_
    by_cases ho : Odd w
    · rw [if_pos ((hodd w).2 ho), if_pos ho]; push_cast; ring
    · rw [if_neg (fun h => ho ((hodd w).1 h)), if_neg ho, mul_zero]
  rw [e]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0]; simp; positivity
  have hqK : (q : ℝ) ≤ K := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    rw [le_div_iff₀ hq0] at hN; nlinarith
  calc (q : ℝ) * ∑ w ∈ Icc 1 N, (if Odd w then (w : ℝ) else 0)
      ≤ q * (((N : ℝ) + 1) ^ 2 / 4) := mul_le_mul_of_nonneg_left (sum_odd_le N) hq0.le
    _ ≤ q * ((K / q + 1) ^ 2 / 4) := by gcongr
    _ = (K : ℝ) ^ 2 / (4 * q) + K / 2 + q / 4 := by field_simp; ring
    _ ≤ _ := by linarith

variable [Fact TernaryGoldbach.PlattGRH] in
/-- **[H, (4.54)–(4.55)]** (with `3/2` in the last term, see `sum_vonMangoldt_mul_not_coprime_le`):
`∑_{a ≤ M, a odd, q | a} |c(a)| a ≤ M² log V/4q + (3c₄/4) MV + (3/2)(U+1)² V log q/4`. -/
theorem sum_abs_coefI2_mul_le {U V M : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hM : 0 ≤ M) {q : ℕ}
    (hq : Odd q) :
    ∑ a ∈ Icc 1 ⌊M⌋₊, (if Odd a ∧ q ∣ a then |coefI2 U V a| * a else 0) ≤
      M ^ 2 * Real.log V / (4 * q) + 3 * c₄ / 4 * M * V +
        3 / 2 * (U + 1) ^ 2 * V * Real.log q / 4 := by
  have hq1 : 1 ≤ q := hq.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  set NV := ⌊V⌋₊
  set NU := ⌊U⌋₊
  set NM := ⌊M⌋₊
  set N := max NM (NV * NU)
  have hNM : (NM : ℝ) ≤ M := Nat.floor_le hM
  have hNU : (NU : ℝ) ≤ U := Nat.floor_le (by linarith)
  -- Step 1: `|c(a)| ≤ ∑_{v | a, …} Λ(v)`, extend the range, and regroup.
  set c0 : ℕ → ℝ := fun a => ∑ v ∈ a.divisors,
    (if (v : ℝ) ≤ V ∧ ((a / v : ℕ) : ℝ) ≤ U then (Λ v : ℝ) else 0)
  have hc0 : ∀ a, |coefI2 U V a| ≤ c0 a := by
    intro a
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    split_ifs
    · rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have : |(μ (a / v) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := v), abs_nonneg ((μ (a / v) : ℝ))]
    · simp
  have hz : ∀ a, NV * NU < a → c0 a = 0 := by
    intro a ha
    refine sum_eq_zero fun v hv => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have hva : v ∣ a := (Nat.mem_divisors.1 hv).1
    have : v * (a / v) ≤ NV * NU := Nat.mul_le_mul (Nat.le_floor h1) (Nat.le_floor h2)
    rw [Nat.mul_div_cancel' hva] at this; omega
  have h1 : ∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then |coefI2 U V a| * a else 0) ≤
      ∑ p ∈ Icc 1 NV ×ˢ Icc 1 NU, (if (Odd (p.1 * p.2) ∧ q ∣ p.1 * p.2) ∧ p.1 * p.2 ≤ NM then
        (Λ p.1 : ℝ) * ((p.1 * p.2 : ℕ) : ℝ) else 0) := by
    calc ∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then |coefI2 U V a| * a else 0)
        ≤ ∑ a ∈ Icc 1 NM, (if (Odd a ∧ q ∣ a) ∧ a ≤ NM then c0 a * a else 0) :=
          sum_le_sum fun a ha => by
            have : a ≤ NM := (mem_Icc.1 ha).2
            by_cases h : Odd a ∧ q ∣ a
            · rw [if_pos h, if_pos ⟨h, this⟩]
              exact mul_le_mul_of_nonneg_right (hc0 a) (Nat.cast_nonneg _)
            · rw [if_neg h, if_neg (fun h' => h h'.1)]
      _ = ∑ a ∈ Icc 1 N, (if (Odd a ∧ q ∣ a) ∧ a ≤ NM then c0 a * a else 0) :=
          sum_subset (Icc_subset_Icc le_rfl (le_max_left _ _)) (fun a ha hna => by
            simp only [mem_Icc] at ha hna; rw [if_neg (fun h => by omega)])
      _ = ∑ a ∈ Icc 1 (NV * NU), (if (Odd a ∧ q ∣ a) ∧ a ≤ NM then c0 a * a else 0) :=
          (sum_subset (Icc_subset_Icc le_rfl (le_max_right _ _)) (fun a ha hna => by
            simp only [mem_Icc] at ha hna
            split_ifs
            · rw [hz a (by omega), zero_mul]
            · rfl)).symm
      _ = ∑ a ∈ Icc 1 (NV * NU), ∑ v ∈ a.divisors,
            (if (v : ℝ) ≤ V ∧ ((a / v : ℕ) : ℝ) ≤ U then
              (if (Odd (v * (a / v)) ∧ q ∣ v * (a / v)) ∧ v * (a / v) ≤ NM then
                (Λ v : ℝ) * ((v * (a / v) : ℕ) : ℝ) else 0) else 0) := by
          refine sum_congr rfl fun a _ => ?_
          simp only [c0]
          split_ifs with h
          · rw [sum_mul]
            refine sum_congr rfl fun v hv => ?_
            have hva : v * (a / v) = a := Nat.mul_div_cancel' (Nat.mem_divisors.1 hv).1
            rw [hva, if_pos h]
            split_ifs <;> simp
          · refine (sum_eq_zero fun v hv => ?_).symm
            have hva : v * (a / v) = a := Nat.mul_div_cancel' (Nat.mem_divisors.1 hv).1
            rw [hva, if_neg h]; split_ifs <;> rfl
      _ = _ := (sum_pairs_eq_sum_divisors (by linarith) (by linarith) (fun v u =>
            if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then
              (Λ v : ℝ) * ((v * u : ℕ) : ℝ) else 0)).symm
  refine h1.trans ?_
  rw [sum_product]
  -- Per `v`.
  have hv : ∀ v ∈ Icc 1 NV, ∑ u ∈ Icc 1 NU, (if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then
      (Λ v : ℝ) * ((v * u : ℕ) : ℝ) else 0) ≤
      (if Nat.Coprime q v then (Λ v : ℝ) / v * (M ^ 2 / (4 * q)) + (Λ v : ℝ) * (3 * M / 4) else 0) +
      (if ¬ Nat.Coprime q v then (Λ v : ℝ) * v * ((U + 1) ^ 2 / 4) else 0) := by
    intro v hv
    have hv1 : 1 ≤ v := (mem_Icc.1 hv).1
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hv1
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := v)
    have hRHS : 0 ≤ (if Nat.Coprime q v then (Λ v : ℝ) / v * (M ^ 2 / (4 * q)) +
        (Λ v : ℝ) * (3 * M / 4) else 0) +
        (if ¬ Nat.Coprime q v then (Λ v : ℝ) * v * ((U + 1) ^ 2 / 4) else 0) := by
      have : 0 ≤ (U + 1) ^ 2 / 4 := by positivity
      split_ifs <;> positivity
    rcases Nat.even_or_odd v with hve | hvo
    · rw [sum_eq_zero fun u _ => by
        rw [if_neg]; rintro ⟨⟨ho, _⟩, _⟩
        exact (Nat.not_odd_iff_even.2 (hve.mul_right u)) ho]
      exact hRHS
    have hfac : ∀ u, (Λ v : ℝ) * ((v * u : ℕ) : ℝ) = (Λ v : ℝ) * v * u := fun u => by
      push_cast; ring
    simp_rw [hfac]
    have hfac2 : ∀ u, (if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then (Λ v : ℝ) * v * u else 0) =
        (Λ v : ℝ) * v * (if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then (u : ℝ) else 0) :=
      fun u => by split_ifs <;> simp
    rw [sum_congr rfl fun u _ => hfac2 u, ← mul_sum]
    by_cases hc : Nat.Coprime q v
    · rw [if_pos hc, if_neg (fun h => h hc), add_zero]
      have hrw : ∑ u ∈ Icc 1 NU, (if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then (u : ℝ) else 0) =
          ∑ u ∈ Icc 1 (min NU (NM / v)), (if Odd u ∧ q ∣ u then (u : ℝ) else 0) := by
        rw [← sum_subset (Icc_subset_Icc le_rfl (min_le_left _ _) :
            Icc 1 (min NU (NM / v)) ⊆ Icc 1 NU)
          (fun u hu hnu => by
            rw [if_neg]
            rintro ⟨_, hle⟩
            simp only [mem_Icc] at hu hnu
            have : u ≤ NM / v := (Nat.le_div_iff_mul_le hv1).2 (by rw [mul_comm]; exact hle)
            omega)]
        refine sum_congr rfl fun u hu => ?_
        have hule : u ≤ NM / v := (mem_Icc.1 hu).2.trans (min_le_right _ _)
        have hvu : v * u ≤ NM := by
          have := (Nat.le_div_iff_mul_le hv1).1 hule; rw [mul_comm]; exact this
        have hodd : Odd (v * u) ↔ Odd u := by
          rw [Nat.odd_mul]; exact ⟨fun h => h.2, fun h => ⟨hvo, h⟩⟩
        have hdvd : q ∣ v * u ↔ q ∣ u := hc.dvd_mul_left
        by_cases h : Odd u ∧ q ∣ u
        · rw [if_pos ⟨⟨hodd.2 h.1, hdvd.2 h.2⟩, hvu⟩, if_pos h]
        · rw [if_neg (fun h' => h ⟨hodd.1 h'.1.1, hdvd.1 h'.1.2⟩), if_neg h]
      rw [hrw]
      have hE := sum_odd_dvd_le hq (min NU (NM / v))
      have hK : ((min NU (NM / v) : ℕ) : ℝ) ≤ M / v := by
        have : ((NM / v : ℕ) : ℝ) ≤ (NM : ℝ) / v := Nat.cast_div_le
        have h2 : ((min NU (NM / v) : ℕ) : ℝ) ≤ ((NM / v : ℕ) : ℝ) := by
          exact_mod_cast min_le_right _ _
        calc ((min NU (NM / v) : ℕ) : ℝ) ≤ (NM : ℝ) / v := h2.trans this
          _ ≤ M / v := div_le_div_of_nonneg_right hNM hv0.le
      have hK0 : (0 : ℝ) ≤ ((min NU (NM / v) : ℕ) : ℝ) := Nat.cast_nonneg _
      calc (Λ v : ℝ) * v * ∑ u ∈ Icc 1 (min NU (NM / v)), (if Odd u ∧ q ∣ u then (u : ℝ) else 0)
          ≤ (Λ v : ℝ) * v * (((min NU (NM / v) : ℕ) : ℝ) ^ 2 / (4 * q) +
              3 * ((min NU (NM / v) : ℕ) : ℝ) / 4) := by gcongr
        _ ≤ (Λ v : ℝ) * v * ((M / v) ^ 2 / (4 * q) + 3 * (M / v) / 4) := by gcongr
        _ = _ := by field_simp
    · rw [if_neg hc, if_pos hc, zero_add]
      have hle : ∑ u ∈ Icc 1 NU, (if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then (u : ℝ) else 0) ≤
          ∑ u ∈ Icc 1 NU, (if Odd u then (u : ℝ) else 0) := sum_le_sum fun u _ => by
        have hodd : Odd (v * u) ↔ Odd u := by
          rw [Nat.odd_mul]; exact ⟨fun h => h.2, fun h => ⟨hvo, h⟩⟩
        split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (hodd.1 h1.1.1) h2 |
          exact Nat.cast_nonneg _
      have h2 := sum_odd_le NU
      calc (Λ v : ℝ) * v * ∑ u ∈ Icc 1 NU, (if (Odd (v * u) ∧ q ∣ v * u) ∧ v * u ≤ NM then (u : ℝ) else 0)
          ≤ (Λ v : ℝ) * v * (((NU : ℝ) + 1) ^ 2 / 4) := by gcongr; exact hle.trans h2
        _ ≤ _ := by gcongr
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib]
  -- The coprime part.
  have hA : ∑ v ∈ Icc 1 NV, (if Nat.Coprime q v then (Λ v : ℝ) / v * (M ^ 2 / (4 * q)) +
      (Λ v : ℝ) * (3 * M / 4) else 0) ≤ M ^ 2 * Real.log V / (4 * q) + 3 * c₄ / 4 * M * V := by
    have h2 : ∑ v ∈ Icc 1 NV, (if Nat.Coprime q v then (Λ v : ℝ) / v * (M ^ 2 / (4 * q)) +
        (Λ v : ℝ) * (3 * M / 4) else 0) ≤
        (∑ v ∈ Icc 1 NV, (Λ v : ℝ) / v) * (M ^ 2 / (4 * q)) +
          (∑ v ∈ Icc 1 NV, (Λ v : ℝ)) * (3 * M / 4) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      split_ifs
      · exact le_rfl
      · have := ArithmeticFunction.vonMangoldt_nonneg (n := v)
        positivity
    refine h2.trans ?_
    have h12 := Helfgott.sum_vonMangoldt_div_le_log V hV
    have h15 := Helfgott.sum_vonMangoldt_lt_book V (show 0 < V by linarith)
    have hc4 : (1.03883 : ℝ) ≤ c₄ := by unfold c₄; norm_num
    have : (∑ v ∈ Icc 1 NV, (Λ v : ℝ)) * (3 * M / 4) ≤ 3 * c₄ / 4 * M * V := by
      have : (∑ v ∈ Icc 1 NV, (Λ v : ℝ)) ≤ c₄ * V := by
        have : 1.03883 * V ≤ c₄ * V := mul_le_mul_of_nonneg_right hc4 (by linarith)
        linarith
      calc (∑ v ∈ Icc 1 NV, (Λ v : ℝ)) * (3 * M / 4) ≤ (c₄ * V) * (3 * M / 4) := by gcongr
        _ = _ := by ring
    have h3 : (∑ v ∈ Icc 1 NV, (Λ v : ℝ) / v) * (M ^ 2 / (4 * q)) ≤
        Real.log V * (M ^ 2 / (4 * q)) := by gcongr
    have : Real.log V * (M ^ 2 / (4 * q)) = M ^ 2 * Real.log V / (4 * q) := by ring
    linarith
  -- The non-coprime part.
  have hB : ∑ v ∈ Icc 1 NV, (if ¬ Nat.Coprime q v then (Λ v : ℝ) * v * ((U + 1) ^ 2 / 4) else 0) ≤
      3 / 2 * (U + 1) ^ 2 * V * Real.log q / 4 := by
    have hD := sum_vonMangoldt_mul_not_coprime_le hq hV
    have e : ∑ v ∈ Icc 1 NV, (if ¬ Nat.Coprime q v then (Λ v : ℝ) * v * ((U + 1) ^ 2 / 4) else 0) =
        (∑ v ∈ Icc 1 NV, (if ¬ Nat.Coprime q v then (Λ v : ℝ) * v else 0)) * ((U + 1) ^ 2 / 4) := by
      rw [sum_mul]; refine sum_congr rfl fun v _ => ?_; split_ifs <;> ring
    rw [e]
    calc (∑ v ∈ Icc 1 NV, (if ¬ Nat.Coprime q v then (Λ v : ℝ) * v else 0)) * ((U + 1) ^ 2 / 4)
        ≤ (3 / 2 * V * Real.log q) * ((U + 1) ^ 2 / 4) := by gcongr
      _ = _ := by ring
  linarith


/-- The main part of `typeI2`: `∑_{a ≤ M, a odd, q | a} c(a) T_{a,∘}(α)`. -/
noncomputable def mainPartI2 (α x M U V : ℝ) (q : ℕ) : ℂ :=
  ∑ a ∈ Icc 1 ⌊M⌋₊, if Odd a ∧ q ∣ a then (coefI2 U V a : ℂ) * Todd α x a else 0

set_option maxHeartbeats 1000000 in
variable [Fact TernaryGoldbach.PlattGRH] in
/-- **[H, (4.50)]** (with the factor `3/2`, see `bound_4_50`): the terms with `q | a ≤ M`. -/
theorem norm_mainPartI2_le {α x δ M U V : ℝ} {a₀ k : ℤ} {q : ℕ} (hx : 0 < x) (hq : 1 ≤ q)
    (h2α : 2 * α = a₀ / q + δ / x + k) (hU : 1 ≤ U) (hV : 1 ≤ V) (hM0 : 0 ≤ M)
    (hMδ : |δ| * M ≤ x / 2) (hMD : M ≤ U * V) :
    ‖mainPartI2 α x M U V q‖ ≤ bound_4_50 x δ q U V := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hc0 := c₀_pos
  have hpi4 : (0 : ℝ) ≤ 1 / 4 - 1 / π ^ 2 := by
    have := Real.pi_gt_three
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hc4 : (0 : ℝ) < c₄ := by unfold c₄; norm_num
  have hRHS : 0 ≤ bound_4_50 x δ q U V := by
    unfold bound_4_50; simp only []
    have := minInv_nonneg c₀ (π * δ) hc0.le
    have : 0 ≤ Real.log (V * q) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hV (by exact_mod_cast hq))
    positivity
  rcases Nat.even_or_odd q with hqe | hqo
  · have : mainPartI2 α x M U V q = 0 := by
      refine sum_eq_zero fun a _ => ?_
      rw [if_neg]; rintro ⟨ho, hd⟩
      exact (Nat.not_even_iff_odd.2 ho) ((even_iff_two_dvd.2 (even_iff_two_dvd.1 hqe)).trans_dvd hd |>
        fun h => h)
    rw [this, norm_zero]; exact hRHS
  set NM := ⌊M⌋₊
  have hNM : (NM : ℝ) ≤ M := Nat.floor_le hM0
  -- Per-term data from `Todd_main`.
  have hT : ∀ a : ℕ, ∃ E : ℂ, Odd a → q ∣ a → 1 ≤ a → a ≤ NM →
      Todd α x a = e ((a₀ + k * q) / 2) * ((x / (2 * a) : ℝ) * eta2hat (-(δ / 2)) + E) ∧
      ‖E‖ ≤ a / x * (c₀ / (2 * π ^ 2)) * (π ^ 2 - 4) := by
    intro a
    by_cases h : Odd a ∧ q ∣ a ∧ 1 ≤ a ∧ a ≤ NM
    · obtain ⟨ho, ⟨m', rfl⟩, h1, hle⟩ := h
      have hm'o : Odd m' := (Nat.odd_mul.1 ho).2
      have hr : |δ * (q * m' : ℕ) / x| ≤ 1 / 2 := by
        have hqm : ((q * m' : ℕ) : ℝ) ≤ M := (by exact_mod_cast hle : ((q * m' : ℕ) : ℝ) ≤ NM).trans hNM
        rw [abs_div, abs_mul, abs_of_pos hx, Nat.abs_cast, div_le_iff₀ hx]
        nlinarith [abs_nonneg δ]
      obtain ⟨E, hE1, hE2⟩ := Todd_main hx hq hm'o h2α hr
      exact ⟨E, fun _ _ _ _ => ⟨hE1, hE2⟩⟩
    · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose E hE using hT
  set κ := e ((a₀ + k * q) / 2)
  set η0 := eta2hat (-(δ / 2))
  have hsplit : mainPartI2 α x M U V q = κ * (((x / 2 : ℝ) : ℂ) * η0 *
        ((∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then coefI2 U V a * (1 / a) else 0) : ℝ) : ℂ) +
      ∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then (coefI2 U V a : ℂ) * E a else 0)) := by
    rw [mainPartI2, Complex.ofReal_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (mem_Icc.1 ha).1
    have haN : a ≤ NM := (mem_Icc.1 ha).2
    by_cases h : Odd a ∧ q ∣ a
    · rw [if_pos h, if_pos h, if_pos h, (hE a h.1 h.2 ha1 haN).1]
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      push_cast; field_simp
    · rw [if_neg h, if_neg h, if_neg h]; simp
  rw [hsplit, norm_mul, norm_e, one_mul]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖((x / 2 : ℝ) : ℂ) * η0 *
      ((∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then coefI2 U V a * (1 / a) else 0) : ℝ) : ℂ)‖ ≤
      x / (2 * q) * minInv c₀ (π * δ) * Real.log (V * q) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hS := abs_sum_coefI2_div_le hU hV hM0 hqo
    have hη := norm_eta2hat_le_minInv δ
    have := minInv_nonneg c₀ (π * δ) hc0.le
    rw [Real.log_mul (by linarith) hq0.ne']
    calc x / 2 * ‖η0‖ * |∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then coefI2 U V a * (1 / a) else 0)|
        ≤ x / 2 * minInv c₀ (π * δ) * ((Real.log q + Real.log V) / q) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : ‖∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then (coefI2 U V a : ℂ) * E a else 0)‖ ≤
      c₀ * (π ^ 2 - 4) / (2 * π ^ 2 * x) *
        (M ^ 2 * Real.log V / (4 * q) + 3 * c₄ / 4 * M * V + 3 / 2 * (U + 1) ^ 2 * V * Real.log q / 4) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a ∈ Icc 1 NM, ‖(if Odd a ∧ q ∣ a then (coefI2 U V a : ℂ) * E a else 0)‖ ≤
        c₀ * (π ^ 2 - 4) / (2 * π ^ 2 * x) * (if Odd a ∧ q ∣ a then |coefI2 U V a| * a else 0) := by
      intro a ha
      by_cases h : Odd a ∧ q ∣ a
      · rw [if_pos h, if_pos h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hE2 := (hE a h.1 h.2 (mem_Icc.1 ha).1 (mem_Icc.1 ha).2).2
        calc |coefI2 U V a| * ‖E a‖ ≤ |coefI2 U V a| * (a / x * (c₀ / (2 * π ^ 2)) * (π ^ 2 - 4)) :=
              mul_le_mul_of_nonneg_left hE2 (abs_nonneg _)
          _ = _ := by field_simp
      · rw [if_neg h, if_neg h, norm_zero, mul_zero]
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have hpi2 : (0 : ℝ) ≤ π ^ 2 - 4 := by have := Real.pi_gt_three; nlinarith
    exact mul_le_mul_of_nonneg_left (sum_abs_coefI2_mul_le hU hV hM0 hqo) (by positivity)
  refine (add_le_add h1 h2).trans ?_
  unfold bound_4_50; simp only []
  have hD : M ^ 2 ≤ (U * V) ^ 2 := by gcongr
  have hMV : M * V ≤ U * V * V := by gcongr
  have e : c₀ * (π ^ 2 - 4) / (2 * π ^ 2 * x) = 2 * (1 / 4 - 1 / π ^ 2) * c₀ / x := by
    field_simp; ring
  rw [e]
  have hk : 0 ≤ 2 * (1 / 4 - 1 / π ^ 2) * c₀ / x := by positivity
  have hstep : 2 * (1 / 4 - 1 / π ^ 2) * c₀ / x *
      (M ^ 2 * Real.log V / (4 * q) + 3 * c₄ / 4 * M * V + 3 / 2 * (U + 1) ^ 2 * V * Real.log q / 4) ≤
      2 * (1 / 4 - 1 / π ^ 2) * c₀ / x *
      ((U * V) ^ 2 * Real.log V / (4 * q) + 3 * c₄ / 4 * (U * V * V) + 3 / 2 * (U + 1) ^ 2 * V * Real.log q / 4) := by
    apply mul_le_mul_of_nonneg_left _ hk
    have h3 : 3 * c₄ / 4 * M * V ≤ 3 * c₄ / 4 * (U * V * V) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hMV (by positivity)
    have h4 : M ^ 2 * Real.log V / (4 * q) ≤ (U * V) ^ 2 * Real.log V / (4 * q) := by gcongr
    linarith
  have e2 : 2 * (1 / 4 - 1 / π ^ 2) * c₀ / x *
      ((U * V) ^ 2 * Real.log V / (4 * q) + 3 * c₄ / 4 * (U * V * V) + 3 / 2 * (U + 1) ^ 2 * V * Real.log q / 4) =
      (1 / 4 - 1 / π ^ 2) * c₀ * ((U * V) ^ 2 * Real.log V / (2 * q * x) + 3 * c₄ / 2 * (U * V ^ 2 / x) +
        3 / 2 * ((U + 1) ^ 2 * V / (2 * x) * Real.log q)) := by
    field_simp; ring
  linarith


/-- The terms of `typeI2` not in `mainPartI2`. -/
noncomputable def restPartI2 (α x M U V : ℝ) (q : ℕ) : ℂ :=
  ∑ a ∈ Icc 1 (⌊V⌋₊ * ⌊U⌋₊), if Odd a ∧ ¬ (q ∣ a ∧ (a : ℝ) ≤ M) then
    (coefI2 U V a : ℂ) * Todd α x a else 0

theorem typeI2_eq_main_add_rest {α x M U V : ℝ} {q : ℕ} (hx : 0 < x) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hM0 : 0 ≤ M) : typeI2 α x U V = mainPartI2 α x M U V q + restPartI2 α x M U V q := by
  set NV := ⌊V⌋₊
  set NU := ⌊U⌋₊
  set NM := ⌊M⌋₊
  have hz : ∀ a, NV * NU < a → coefI2 U V a = 0 := fun a ha => coefI2_eq_zero_of_gt hU hV ha
  rw [typeI2_eq hx hU hV, restPartI2, mainPartI2]
  have hsplit : ∀ a ∈ Icc 1 (NV * NU), (if Odd a then (coefI2 U V a : ℂ) * Todd α x a else 0) =
      (if Odd a ∧ (q ∣ a ∧ (a : ℝ) ≤ M) then (coefI2 U V a : ℂ) * Todd α x a else 0) +
      (if Odd a ∧ ¬ (q ∣ a ∧ (a : ℝ) ≤ M) then (coefI2 U V a : ℂ) * Todd α x a else 0) := by
    intro a _
    by_cases h1 : Odd a <;> by_cases h2 : (q ∣ a ∧ (a : ℝ) ≤ M) <;> simp [h1, h2]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  congr 1
  -- Both main sums equal the sum over `a ≤ max(NM, NV NU)`.
  set N := max NM (NV * NU)
  have hA : ∑ a ∈ Icc 1 (NV * NU), (if Odd a ∧ (q ∣ a ∧ (a : ℝ) ≤ M) then
      (coefI2 U V a : ℂ) * Todd α x a else 0) =
      ∑ a ∈ Icc 1 N, (if Odd a ∧ (q ∣ a ∧ (a : ℝ) ≤ M) then (coefI2 U V a : ℂ) * Todd α x a else 0) :=
    sum_subset (Icc_subset_Icc le_rfl (le_max_right _ _)) (fun a ha hna => by
      simp only [mem_Icc] at ha hna
      split_ifs
      · rw [hz a (by omega)]; simp
      · rfl)
  have hB : ∑ a ∈ Icc 1 NM, (if Odd a ∧ q ∣ a then (coefI2 U V a : ℂ) * Todd α x a else 0) =
      ∑ a ∈ Icc 1 N, (if Odd a ∧ (q ∣ a ∧ (a : ℝ) ≤ M) then (coefI2 U V a : ℂ) * Todd α x a else 0) := by
    rw [← sum_subset (Icc_subset_Icc le_rfl (le_max_left _ _) : Icc 1 NM ⊆ Icc 1 N) (fun a ha hna => by
      simp only [mem_Icc] at ha hna
      rw [if_neg]
      rintro ⟨_, _, hle⟩
      have : a ≤ NM := Nat.le_floor hle
      omega)]
    refine sum_congr rfl fun a ha => ?_
    have hle : (a : ℝ) ≤ M := (Nat.cast_le.2 (mem_Icc.1 ha).2).trans (Nat.floor_le hM0)
    by_cases h : Odd a ∧ q ∣ a
    · rw [if_pos h, if_pos ⟨h.1, h.2, hle⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  rw [hA, hB]

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeITotal.lean ====

variable [Fact TernaryGoldbach.RamareMoebius]

/-!
# Type I totals [H, §6.2.1]: `S_{I,1}`
-/

open Real Finset
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (eta2)

/-- The bound on `|∑_{m ≤ U/q, (m,2q)=1} μ(m)/m|` from (2.20), (2.22):
`min(1, 2.8(2q/φ(2q))/log(U/2q²))` (the second only if `2q² < U`; [H] has `4/5` from [Ramb], we prove
`2.8` in `Prelim/LiouvilleBound.lean`). -/
noncomputable def muBound (U : ℝ) (q : ℕ) : ℝ :=
  if 2 * (q : ℝ) ^ 2 < U then
    min 1 (2.8 * (2 * q / Nat.totient (2 * q)) / Real.log (U / (2 * q ^ 2))) else 1

/-- The bound on `|(log·η₂)^(-δ/2)|` from (B.17), (B.18): `min(2 - log 4, 96 log 2/(πδ)²)`. -/
noncomputable def logFourierBound (δ : ℝ) : ℝ :=
  if δ = 0 then 2 - Real.log 4 else min (2 - Real.log 4) (96 * Real.log 2 / (π * δ) ^ 2)

theorem abs_muSum_one_le {U : ℝ} {q : ℕ} (hq : 1 ≤ q) (hU : 0 < U) :
    |muSum U q (2 * q) fun _ => 1| ≤ muBound U q := by
  have h2q : 1 ≤ 2 * q := by omega
  have h1 : |muSum U q (2 * q) fun _ => 1| ≤ 1 := by
    have := Prelim.abs_sum_moebius_div_coprime_le_one (U / q) h2q
    simpa [muSum] using this
  unfold muBound
  split_ifs with h
  · refine le_min h1 ?_
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have h2 : ((2 * q : ℕ) : ℝ) < U / q := by
      push_cast; rw [lt_div_iff₀ hq0]; nlinarith
    have := Prelim.abs_sum_moebius_div_coprime_le_log h2q h2
    have e1 : (muSum U q (2 * q) fun _ => 1) =
        ∑ n ∈ Icc 1 ⌊U / q⌋₊, (if Nat.Coprime n (2 * q) then (μ n : ℝ) / n else 0) := by
      simp [muSum]
    have e2 : U / q / ((2 * q : ℕ) : ℝ) = U / (2 * q ^ 2) := by push_cast; field_simp
    rw [e1]; refine this.trans (le_of_eq ?_)
    rw [e2]; push_cast; ring
  · exact h1

theorem abs_muSum_log_le {x U : ℝ} {q : ℕ} (hq : 1 ≤ q) (hU : 0 < U) (hUx : U ≤ x) :
    |muSum U q (2 * q) fun m => Real.log (x / (m * q))| ≤
      (2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q := by
  have h2q : 1 ≤ 2 * q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsplit : (muSum U q (2 * q) fun m => Real.log (x / (m * q))) =
      (∑ n ∈ Icc 1 ⌊U / q⌋₊, if Nat.Coprime n (2 * q) then (μ n : ℝ) / n * Real.log (U / q / n)
        else 0) + Real.log (x / U) * muSum U q (2 * q) (fun _ => 1) := by
    unfold muSum
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.1 hm).1
    split_ifs
    · dsimp only
      have hx0 : 0 < x := lt_of_lt_of_le hU hUx
      rw [show x / (m * q) = (U / q / m) * (x / U) by field_simp,
        Real.log_mul (by positivity) (by positivity)]
      ring
    · ring
  rw [hsplit]
  have h1 := Prelim.abs_sum_moebius_div_log_coprime_le (x := U / q) (by positivity) h2q
  have h2 := abs_muSum_one_le hq hU
  have hl : 0 ≤ Real.log (x / U) := Real.log_nonneg (by rw [le_div_iff₀ hU]; linarith)
  push_cast at h1
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left h2 hl

omit [Fact TernaryGoldbach.RamareMoebius] in
theorem norm_fourier_logeta2_half_le (δ : ℝ) :
    ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ ≤ logFourierBound δ := by
  unfold logFourierBound
  split_ifs with h
  · exact norm_fourier_logeta2_le _
  · refine le_min (norm_fourier_logeta2_le _) ?_
    have hd := norm_fourier_logeta2_le_decay (-(δ / 2))
    have hp : 0 < (π * δ) ^ 2 := by have := Real.pi_pos; positivity
    rw [le_div_iff₀ hp]
    calc ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ * (π * δ) ^ 2
        = (2 * π * -(δ / 2)) ^ 2 * ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ := by ring
      _ ≤ _ := hd

/-- **[H, §6.2.1]**, our version of (6.3)/(6.4): for `U ≤ Q₀/2`,
`|S_{I,1}| ≤ (x/2q) min(1, c₀/(πδ)²) (2q/φ(2q) + 2.67 + log(x/U) μ_U)` ([H]: `1.00303 (2q/φ(2q))`)
`+ (x/2q) min(2 - log 4, 96 log 2/(πδ)²) μ_U + c₀(1/2 - 2/π²)(U²/(4qx) log(√e x/U) + 1/e)`
`+ (4.41)`, with `μ_U = min(1, 2.8(2q/φ(2q))/log(U/2q²))`. -/
theorem typeI1_le {α x δ Q₀ U : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q₀)
    (hU : √3 ≤ U) (hUx : U ≤ min (x / 4) (x / rexp 1)) (hUQ : U ≤ Q₀ / 2) :
    ‖typeILog α x U‖ ≤
      x / (2 * q) * minInv c₀ (π * δ) *
          ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q) +
        x / (2 * q) * logFourierBound δ * muBound U q +
        c₀ * (1 / 2 - 2 / π ^ 2) * (U ^ 2 / (4 * q * x) * Real.log (rexp (1 / 2) * x / U) +
          1 / rexp 1) +
        bound_4_41 x q U := by
  have hle := lemma_4_2_3 h hU hUx (Or.inr hUQ)
  obtain ⟨hq, -, -, hδQ₀, hqQ₀⟩ := h
  have hU0 : 0 < U := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hU
  have hx : 0 < x := by have := hUx.trans (min_le_left _ _); linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  -- `M = U`.
  have hM : Mof x δ q U = U := by
    unfold Mof
    split_ifs with hδ
    · rfl
    · refine min_eq_right ?_
      have hδp : 0 < |δ| := abs_pos.2 hδ
      have hQ0 : 0 < Q₀ := lt_of_lt_of_le hq0 hqQ₀
      have hQ₀ : Q₀ ≤ x / (|δ| * q) := by
        rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity)] at hδQ₀
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
  refine hle.trans ?_
  unfold bound_4_40
  rw [hM]
  have hUx' : U ≤ x := by have := hUx.trans (min_le_left _ _); linarith
  have hmi : 0 ≤ minInv c₀ (π * δ) := by
    unfold minInv; split_ifs
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by norm_num [c₀]) (sq_nonneg _))
  have hA := abs_muSum_log_le (x := x) hq hU0 hUx'
  have hB := abs_muSum_one_le hq hU0
  have hF := norm_fourier_logeta2_half_le δ
  have hc : 0 ≤ x / (2 * q) := by positivity
  have hmb : 0 ≤ muBound U q := (abs_nonneg _).trans hB
  have h1 : x / (2 * q) * minInv c₀ (π * δ) *
      |muSum U q (2 * q) fun m => Real.log (x / (m * q))| ≤ x / (2 * q) * minInv c₀ (π * δ) *
        ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q) :=
    mul_le_mul_of_nonneg_left hA (mul_nonneg hc hmi)
  have h2 : x / (2 * q) * ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ *
      |muSum U q (2 * q) fun _ => 1| ≤ x / (2 * q) * logFourierBound δ * muBound U q :=
    mul_le_mul (mul_le_mul_of_nonneg_left hF hc) hB (abs_nonneg _)
      (mul_nonneg hc ((norm_nonneg _).trans hF))
  linarith

end TernaryGoldbach.MinorArcs


