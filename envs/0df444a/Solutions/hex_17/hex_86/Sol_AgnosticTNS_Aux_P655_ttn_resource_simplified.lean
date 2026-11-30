-- Prove2me | solution 1 for AgnosticTNS.Aux.P655.ttn_resource_simplified
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:23:57.932838+00:00
-- url     : https://prove2.me/submissions/f3007741-8b05-4d10-a711-6f38f57281bb

import Mathlib

namespace AgnosticTNS.Aux.P655pf

lemma pow_clog_le (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) : d ^ Nat.clog d r ≤ d * r := by
  rcases Nat.lt_or_ge 1 r with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < d) h
    have hpos : 0 < Nat.clog d r := Nat.clog_pos (by omega) h
    calc d ^ Nat.clog d r = d * d ^ (Nat.clog d r).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
      _ ≤ d * r := Nat.mul_le_mul_left _ h1.le
  · have : r = 1 := by omega
    subst this
    simp [Nat.clog_one_right]; omega

lemma pow_kappa_le (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) : d ^ max 1 (Nat.clog d r) ≤ d * r := by
  rcases Nat.eq_zero_or_pos (Nat.clog d r) with h | h
  · rw [h]; simpa using Nat.le_mul_of_pos_right d hr
  · rw [max_eq_right h]; exact pow_clog_le d r hd hr

end AgnosticTNS.Aux.P655pf

open AgnosticTNS.Aux.P655pf in
theorem solution (d χ k b : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) :
    d ^ max 1 (Nat.clog d χ) ≤ d * χ ∧
      χ ^ k * d ^ (k * (1 + b * max 1 (Nat.clog d χ))) ≤ (d * χ) ^ (k * (b + 1)) := by
  have hκ := pow_kappa_le d χ hd hχ
  refine ⟨hκ, ?_⟩
  set κ := max 1 (Nat.clog d χ)
  calc χ ^ k * d ^ (k * (1 + b * κ)) = χ ^ k * d ^ k * ((d ^ κ) ^ b) ^ k := by
        rw [mul_add, mul_one, pow_add, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ χ ^ k * d ^ k * ((d * χ) ^ b) ^ k := by gcongr
    _ = (d * χ) ^ (k * (b + 1)) := by ring
