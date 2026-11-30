-- Prove2me | solution 1 for AgnosticTNS.Aux.C52.copy_bound_substitution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:31:32.130213+00:00
-- url     : https://prove2.me/submissions/cf31977b-28de-41a3-92bb-07184643a83b

import Mathlib

namespace AgnosticTNS.Aux.C52pf

/-- `d ^ max 1 (clog d ⌈X⌉₊) ≤ d * X` for `X ≥ 1`. -/
lemma pow_p_le (d : ℕ) (hd : 2 ≤ d) (X : ℝ) (hX : 1 ≤ X) :
    ((d ^ max 1 (Nat.clog d ⌈X⌉₊) : ℕ) : ℝ) ≤ d * X := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rcases Nat.eq_zero_or_pos (Nat.clog d ⌈X⌉₊) with h | h
  · rw [h]; simp; nlinarith
  · rw [max_eq_right h]
    have hc : 1 < ⌈X⌉₊ := by
      by_contra hc
      push Not at hc
      have : Nat.clog d ⌈X⌉₊ = 0 := Nat.clog_of_right_le_one hc d
      omega
    have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < d) hc
    have h2 : ((d ^ (Nat.clog d ⌈X⌉₊).pred : ℕ) : ℝ) < X := by
      have : d ^ (Nat.clog d ⌈X⌉₊).pred + 1 ≤ ⌈X⌉₊ := h1
      have h3 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      have : ((d ^ (Nat.clog d ⌈X⌉₊).pred : ℕ) : ℝ) + 1 ≤ ⌈X⌉₊ := by exact_mod_cast this
      linarith
    have e : d ^ Nat.clog d ⌈X⌉₊ = d * d ^ (Nat.clog d ⌈X⌉₊).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h]
    rw [e]; push_cast
    push_cast at h2
    exact (mul_le_mul_of_nonneg_left h2.le hd0.le)


end AgnosticTNS.Aux.C52pf

open AgnosticTNS.Aux.C52pf in
theorem solution (n d χ b : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (n : ℝ) ^ 5 * (χ : ℝ) ^ 2 / ε ^ 5 *
        (d : ℝ) ^ (2 * (1 + b * max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / ε ^ 2⌉₊))) ≤
      2048 ^ (2 * b) * (d : ℝ) ^ (2 + 2 * b) * (n : ℝ) ^ (5 + 4 * b) * (χ : ℝ) ^ (2 + 2 * b) /
        ε ^ (5 + 4 * b) := by
  set X : ℝ := 2048 * (n : ℝ) ^ 2 * χ / ε ^ 2 with hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hχ1 : (1 : ℝ) ≤ χ := by exact_mod_cast hχ
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * χ := by nlinarith
    nlinarith
  set p := max 1 (Nat.clog d ⌈X⌉₊)
  have hp : ((d ^ p : ℕ) : ℝ) ≤ d * X := pow_p_le d hd X hX1
  push_cast at hp
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have key : (d : ℝ) ^ (2 * (1 + b * p)) ≤ (d : ℝ) ^ 2 * (d * X) ^ (2 * b) := by
    rw [show 2 * (1 + b * p) = 2 + p * (2 * b) by ring, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) (by positivity)
  calc (n : ℝ) ^ 5 * (χ : ℝ) ^ 2 / ε ^ 5 * (d : ℝ) ^ (2 * (1 + b * p))
      ≤ (n : ℝ) ^ 5 * (χ : ℝ) ^ 2 / ε ^ 5 * ((d : ℝ) ^ 2 * (d * X) ^ (2 * b)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2048 ^ (2 * b) * (d : ℝ) ^ (2 + 2 * b) * (n : ℝ) ^ (5 + 4 * b) * (χ : ℝ) ^ (2 + 2 * b) /
        ε ^ (5 + 4 * b) := by
        rw [hX, mul_pow, div_pow, ← pow_mul]
        field_simp
        ring
