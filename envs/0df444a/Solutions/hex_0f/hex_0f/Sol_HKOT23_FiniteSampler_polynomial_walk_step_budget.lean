-- Prove2me | solution 1 for HKOT23.FiniteSampler.polynomial_walk_step_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:26:02.921175+00:00
-- url     : https://prove2.me/submissions/1d4d9765-c5fc-4dbd-80ce-cffe7a9ee735

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) (k : ℕ)
    (b p L : ℕ) (δ lam τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1/2) (hδ : 0 < δ)
    (hp : (p:ℝ)+1 ≤ 411*((b:ℝ)+1))
    (hδinv : δ⁻¹ ≤ A*((b:ℝ)+1)^k*((p:ℝ)+1)^k)
    (hlam : 0 < lam) (hlam' : lam ≤ 1)
    (hlog : Real.log (1/lam) ≤ B*((b:ℝ)+1)^2*(1+Real.log (1/τ)))
    (hL : (L:ℝ) ≤ 2+Real.log (1/lam)/δ) :
    (L:ℝ) ≤ (2+B*A*411^k)*((b:ℝ)+1)^(2*k+2)*(1+Real.log (1/τ)) := by
  let x := (b:ℝ)+1
  let y := 1+Real.log (1/τ)
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hy : 1 ≤ y := by
    have H := Real.log_nonneg (show 1 ≤ 1/τ from (le_div_iff₀ hτ).mpr (by linarith))
    dsimp [y]
    linarith
  have H := pow_le_pow_left₀ (show 0 ≤ (p:ℝ)+1 by positivity) hp k
  have hD : δ⁻¹ ≤ A*411^k*x^(2*k) := by
    calc
      _ ≤ A*x^k*((p:ℝ)+1)^k := hδinv
      _ ≤ A*x^k*(411*x)^k := by gcongr
      _ = _ := by rw [mul_pow,two_mul,pow_add]; ring
  have hlogpos : 0 ≤ Real.log (1/lam) :=
    Real.log_nonneg ((le_div_iff₀ hlam).mpr (by simpa using hlam'))
  have pp : 1 ≤ x^(2*k+2)*y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) hy
  change (L:ℝ) ≤ (2+B*A*411^k)*x^(2*k+2)*y
  calc
    _ ≤ 2+Real.log (1/lam)*δ⁻¹ := by rwa [div_eq_mul_inv] at hL
    _ ≤ 2+(B*x^2*y)*(A*411^k*x^(2*k)) := by
      exact add_le_add_right (mul_le_mul hlog hD (inv_nonneg.mpr hδ.le) (by positivity)) _
    _ = 2+(B*A*411^k)*(x^(2*k+2)*y) := by rw [pow_add]; ring
    _ ≤ _ := by
      have Hp := mul_le_mul_of_nonneg_left pp (show (0:ℝ) ≤ 2 by norm_num)
      linarith
