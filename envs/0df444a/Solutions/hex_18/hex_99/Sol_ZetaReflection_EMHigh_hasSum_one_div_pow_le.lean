-- Prove2me | solution 1 for ZetaReflection.EMHigh.hasSum_one_div_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T07:51:29.662743+00:00
-- url     : https://prove2.me/submissions/47fc3ff7-b97c-4ad0-b013-7cf552a4791c

import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh
import Definitions.hex_b8.hex_ef.Def_ArdaRH65K_Turing121_EMZetaTail
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues

/-  EMZetaHigh.lean -- the GENERAL-ORDER Euler-Maclaurin representation of ζ with an explicit,
    PROVED remainder bound (lane emhigh, memo ANDURIL_ARB_DISCHARGE_2026-09-23 section 3 / step 2
    node `AND_em_zeta_orderK`).

    The island's order-3 chain (`EMZetaTail.em_zeta_strip3`) stops at the saw-3 remainder.  This
    file raises the order to ANY `m ≥ 1` by induction, so the finite part carries every Bernoulli
    correction `B_2, B_4, …, B_{2K}` and the remainder decays like `N^{-(Re s + 2K - 1)}`:

      M1.  `poch`, `emC`            -- rising factorial `s(s+1)…(s+k-1)` and the k-th x-derivative
                                       coefficient `(-1)^k (s)_k` of `x^{-s}`.
      M2.  `em_tail_step`           -- ONE saw-order-raising step on the tail `[N, ∞)`, any k ≥ 1
                                       (generalises `EMZetaTail.em_tail2_step` / `em_tail3_step`).
      M3.  `emTail_unroll`          -- the induction: the saw-1 tail equals the explicit Bernoulli
                                       sum plus `(-1)^(m-1) emTail m / m!`.
      M4.  `em_zeta_order`          -- the general-order identity for `riemannZeta` on `Re s > 0`.
      M5.  `emTail_norm_le`         -- remainder bound from any sup bound of the order-m saw.
      M6.  `abs_sawBernoulli_even_le` -- `|B̃_{2K}(x)| ≤ |B_{2K}|` for every K ≥ 1 (Mathlib's
                                       Fourier cosine series of the Bernoulli polynomials).
      M6'. `abs_sawBernoulli_odd_le`  -- `|B̃_{2K+1}(x)| ≤ 2(2K+1)!/(2π)^{2K+1} (1 + (π²/6−1)/2^{2K−1})`
                                       (Fourier sine series + `ζ(p) ≤ 1 + (π²/6−1)/2^{p−2}`).
      M7.  `em_zeta_orderK_enclosure` -- THE THEOREM (general K), even-saw remainder:
             ‖ζ(s) − emFinite K s N‖ ≤ |B_{2K}|/(2K)! · ‖(s)_{2K}‖ · N^{-(σ+2K-1)}/(σ+2K-1),
           and `em_zeta_orderK_enclosure_odd`, the same finite part with the saw-(2K+1) remainder
             ‖ζ(s) − emFinite K s N‖ ≤ 2(1+(π²/6−1)/2^{2K−1})/(2π)^{2K+1} · ‖(s)_{2K+1}‖ · N^{-(σ+2K)}/(σ+2K)
           (smaller by about `|s+2K|/(2πN)`), with the evaluator-facing Dirichlet form
           `emFinite = Σ_{n<N} n^{-s} + N^{-s}·emCorr`; `em_line_remainder_le` / `_odd_le` are the
           critical-line forms with a rational majorant `Q` of the Pochhammer norm and `r ≤ √N`.
      M8.  exact Bernoulli numbers `B_2 … B_12` (the K ≤ 6 constants).

    conjecture1_proved = False.  A classical analysis lemma (Euler-Maclaurin), not a proof of RH.
-/



open MeasureTheory intervalIntegral Set Filter Topology Complex
open scoped Real Nat

section
namespace ZetaReflection
end ZetaReflection
open ZetaReflection

section
namespace ZetaReflection.EMHigh
end ZetaReflection.EMHigh
open ZetaReflection.EMHigh

/-! ## M1. Rising factorial and the derivative coefficients of `x^{-s}`. -/



















/-! ## M2. The general saw-order-raising step on the tail `[N, ∞)`. -/









/-! ## M3. The induction: unrolling the saw-1 tail to any order. -/





/-! ## M4. The general-order identity for `riemannZeta`. -/





/-! ## M5. The remainder bound from a sup bound of the order-m saw. -/



/-! ## M6. The sup bound `|B̃_{2K}(x)| ≤ |B_{2K}|` (general K ≥ 1). -/





/-! ## M6'. The odd sup bound `|B̃_{2K+1}(x)| ≤ 2 (2K+1)! ζ(2K+1) / (2π)^{2K+1}` (general K ≥ 1),
    with the elementary majorant `ζ(p) ≤ 1 + (π²/6 − 1)/2^(p−2)`. -/


theorem solution {p : ℕ} (hp : 2 ≤ p) {S : ℝ}
    (hS : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ p) S) :
    S ≤ 1 + (π ^ 2 / 6 - 1) / 2 ^ (p - 2) := by
  set c : ℝ := 1 / 2 ^ (p - 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hg : HasSum (fun n : ℕ => (if n = 1 then (1 - c) else 0) + c * (1 / (n : ℝ) ^ 2))
      ((1 - c) + c * (π ^ 2 / 6)) :=
    (hasSum_ite_eq 1 (1 - c)).add (hasSum_zeta_two.mul_left c)
  have hle : ∀ n : ℕ, 1 / (n : ℝ) ^ p ≤ (if n = 1 then (1 - c) else 0) + c * (1 / (n : ℝ) ^ 2) := by
    intro n
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · have hp0 : p ≠ 0 := by omega
        simp [hp0]
      · simp
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hne : n ≠ 1 := by omega
      simp only [hne, if_false, zero_add]
      have hnpos : (0 : ℝ) < n := by linarith
      have hpow : (n : ℝ) ^ 2 * 2 ^ (p - 2) ≤ (n : ℝ) ^ p := by
        have : (n : ℝ) ^ p = (n : ℝ) ^ 2 * (n : ℝ) ^ (p - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [this]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn _) (by positivity)
      rw [hc, div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [hpow, mul_comm ((n : ℝ) ^ 2) (2 ^ (p - 2))]
  have h := hasSum_le hle hS hg
  have e : (1 - c) + c * (π ^ 2 / 6) = 1 + (π ^ 2 / 6 - 1) / 2 ^ (p - 2) := by
    rw [hc]; field_simp; ring
  linarith [h, e]
