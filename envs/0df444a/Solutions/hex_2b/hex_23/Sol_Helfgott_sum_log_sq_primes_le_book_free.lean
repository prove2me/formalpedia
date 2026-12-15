-- Prove2me | solution 1 for Helfgott.sum_log_sq_primes_le_book_free
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T16:25:41.626577+00:00
-- url     : https://prove2.me/submissions/d7c69b4f-c557-407d-8954-aed1c1eebdb1

-- Lean formalization by OpenAI Codex for Barry Zhou.
-- Helfgott (2.19): split at 3y/4 to keep a fixed saving in the lower interval.
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap
import Theorems.hex_3f.hex_a7.Thm_TaoFivePrimes_schoenfeld_psi_error_large

open Real Finset
open scoped ArithmeticFunction.vonMangoldt

private lemma log_lower {x : ℝ} (hx : 1000000 ≤ x) : 10 ≤ log x := by
  have h := log_le_log (by positivity : (0 : ℝ) < 2 ^ 15)
    (show (2 : ℝ) ^ 15 ≤ x by linarith)
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

private lemma psi_error {y t : ℝ} (hy : 2e6 ≤ y) (hl : y / 2 ≤ t) :
    |Chebyshev.psi t - t| * log y ≤ 0.04 * t ∧ |Chebyshev.psi t - t| ≤ 0.004 * t := by
  have ht : 1000000 ≤ t := by linarith
  have hpos : 0 < t := by linarith
  have hL := log_lower (x := y) (by linarith)
  have hE : |Chebyshev.psi t - t| * log y ≤ 0.04 * t := by
    rcases le_or_gt t (10 ^ 8) with h | h
    · have hlog : log y ≤ 20 := by
        have hp := log_le_log (show 0 < y by linarith)
          (show y ≤ (2 : ℝ) ^ 28 by linarith)
        rw [log_pow] at hp
        norm_num at hp
        linarith [log_two_lt_d9]
      have he := Helfgott.psi_cert_gap t (by linarith) (by linarith)
      calc
        _ ≤ (4 / 5 * √t) * 20 := mul_le_mul he hlog (by linarith) (by positivity)
        _ ≤ 0.04 * t := by linarith [sq_nonneg (√t - 1000), sq_sqrt hpos.le]
    · have hlt := log_lower ht
      have hr := log_le_log (show 0 < y by linarith) (show y ≤ 2 * t by linarith)
      rw [log_mul (by norm_num) hpos.ne'] at hr
      have hlog : log y ≤ 1.5 * log t := by linarith [log_two_lt_d9]
      have he := (le_div_iff₀ (show 0 < 40 * log t by linarith)).mp
        (TaoFivePrimes.schoenfeld_psi_error_large t h.le)
      linarith only [he, mul_le_mul_of_nonneg_left hlog (abs_nonneg (Chebyshev.psi t - t)), hpos]
  exact ⟨hE, by linarith only [hE,
    mul_le_mul_of_nonneg_left hL (abs_nonneg (Chebyshev.psi t - t))]⟩

private lemma block {a b C : ℝ} (hab : a ≤ b) (hb : 0 < b)
    (hC : log b ≤ C) (hC0 : 0 ≤ C) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, if Nat.Prime n then log n ^ 2 else 0) ≤
      (Chebyshev.psi b - Chebyshev.psi a) * C := by
  have hsum : Chebyshev.psi b - Chebyshev.psi a = ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ n := by
    unfold Chebyshev.psi
    rw [← sum_Ioc_consecutive _ (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab), add_sub_cancel_left]
  rw [hsum, sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  split_ifs with hp
  · have hn' : (n : ℝ) ≤ b := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le hb.le)
    have hlog : log n ≤ C := (log_le_log (by exact_mod_cast hp.pos) hn').trans hC
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hΛ ⊢
    rw [sq]
    exact mul_le_mul_of_nonneg_left hlog hΛ
  · exact mul_nonneg hΛ hC0

theorem solution {y : ℝ} (hy : 2e6 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * y * Real.log y := by
  let z := 3 / 4 * y
  have hp : 0 < y := by linarith
  have h₁ : y / 2 ≤ z := by dsimp [z]; linarith
  have h₂ : z ≤ y := by dsimp [z]; linarith
  have hL := log_lower (x := y) (by linarith)
  have hz : log z ≤ log y - 1 / 4 := by
    unfold z
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  rw [sum_filter, ← sum_Ioc_consecutive _ (Nat.floor_mono h₁) (Nat.floor_mono h₂)]
  refine (add_le_add (block h₁ (by linarith) hz (by linarith))
    (block h₂ hp le_rfl (by linarith))).trans ?_
  have ha := psi_error hy (le_refl (y/2))
  have hb := psi_error hy h₁
  have hc := psi_error (t := y) hy (by linarith)
  have ht := mul_le_mul_of_nonneg_right (le_abs_self (Chebyshev.psi y - y)) (show 0 ≤ log y by linarith)
  have hu := mul_le_mul_of_nonneg_right (neg_le_abs (Chebyshev.psi (y/2) - y/2))
    (show 0 ≤ log y by linarith)
  have hz' : z = 3 / 4 * y := rfl
  linarith only [ht, hu, ha.1, hc.1, (abs_le.mp ha.2).2, (abs_le.mp hb.2).1, hz', hp]
