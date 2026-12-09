-- Prove2me | solution 1 for HKOT23.FiniteSampler.walk_steps_for_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:27:50.19556+00:00
-- url     : https://prove2.me/submissions/43ea0271-0d77-490a-a33c-4fd77c8d693a

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution (delta lam : ℝ) (hd : 0 < delta) (hd' : delta ≤ 1)
    (hLam : 0 < lam) (hLam' : lam ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ (1-delta)^L ≤ lam ∧
      (L:ℝ) ≤ 2 + Real.log (1/lam)/delta := by
  let r := Real.log (1/lam)/delta
  have hr : 0 ≤ r := by
    exact div_nonneg (Real.log_nonneg ((le_div_iff₀ hLam).mpr (by simpa using hLam'))) hd.le
  let L := ⌈r⌉₊+1
  have hL : r ≤ (L:ℝ) := by
    have H := Nat.le_ceil r
    simp only [L,Nat.cast_add,Nat.cast_one]
    linarith
  have hUp := Nat.ceil_lt_add_one hr
  refine ⟨L,by simp [L],?_,?_⟩
  · have H : 1-delta ≤ Real.exp (-delta) := by
      simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-delta)
    calc
      (1-delta)^L ≤ (Real.exp (-delta))^L :=
        pow_le_pow_left₀ (sub_nonneg.mpr hd') H _
      _ = Real.exp (-(L:ℝ)*delta) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (1/lam)) := by
        apply Real.exp_le_exp.mpr
        have hR : Real.log (1/lam) ≤ (L:ℝ)*delta := (div_le_iff₀ hd).mp hL
        linarith
      _ = lam := by rw [Real.exp_neg,Real.exp_log (by positivity),one_div,inv_inv]
  · change (L:ℝ) ≤ 2+r
    simp only [L,Nat.cast_add,Nat.cast_one]
    linarith
