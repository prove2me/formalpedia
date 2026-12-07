-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_gaussian_factorial_absorption
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T03:17:48.273778+00:00
-- url     : https://prove2.me/submissions/0cc34e2d-8f53-4199-a778-a18845e643c3

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem solution (c : ℝ) (hc : 0 < c) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ k : ℕ, (k:ℝ) ≤ M^(4/9:ℝ) →
      Real.sqrt (k.factorial:ℝ)*Real.exp (-c*M) ≤ Real.exp (-c*M/2) := by
  refine ⟨max 1 ((1/c)^(9:ℕ)), le_max_left _ _, fun M hM k hk => ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hM0 : 0 < M := by linarith
  have hMc : (1/c)^(9:ℕ) ≤ M := le_trans (le_max_right _ _) hM
  -- M^(1/9) ≥ 1/c
  have h19 : 1/c ≤ M^(1/9:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hMc (by norm_num : (0:ℝ) ≤ 1/9)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((9:ℕ):ℝ) * (1/9) = 1 by norm_num,
      Real.rpow_one] at h
  have hsplit : M = M^(8/9:ℝ) * M^(1/9:ℝ) := by
    rw [← Real.rpow_add hM0]; norm_num
  have hk2 : (k:ℝ)^2 ≤ M^(8/9:ℝ) := by
    have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have := pow_le_pow_left₀ h0 hk 2
    rwa [← Real.rpow_natCast (M^(4/9:ℝ)), ← Real.rpow_mul hM0.le, show (4/9:ℝ) * ((2:ℕ):ℝ) = 8/9 by norm_num] at this
  have hkc : (k:ℝ)^2 ≤ c * M := by
    have h89 : 0 ≤ M^(8/9:ℝ) := by positivity
    have : M^(8/9:ℝ) ≤ c * M := by
      have hcm : c * M = c * (M^(8/9:ℝ) * M^(1/9:ℝ)) := congrArg (c * ·) hsplit
      have hm := mul_le_mul_of_nonneg_left h19 (mul_nonneg hc.le h89)
      have hc1 : c * M^(8/9:ℝ) * (1/c) = M^(8/9:ℝ) := by field_simp
      have hc2 : c * M^(8/9:ℝ) * M^(1/9:ℝ) = c * (M^(8/9:ℝ) * M^(1/9:ℝ)) := by ring
      linarith
    linarith
  -- k! ≤ exp (k^2)
  have hfac : (k.factorial:ℝ) ≤ Real.exp ((k:ℝ)^2) := by
    have h1 : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    have h2 : (k:ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k:ℝ)]
    have h3 : (k:ℝ)^k ≤ (Real.exp k)^k := pow_le_pow_left₀ (Nat.cast_nonneg k) h2 k
    rw [← Real.exp_nat_mul] at h3
    calc (k.factorial:ℝ) ≤ Real.exp (k * k) := h1.trans h3
      _ = Real.exp ((k:ℝ)^2) := by ring_nf
  have hsq : Real.sqrt (k.factorial:ℝ) ≤ Real.exp ((k:ℝ)^2 / 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [← Real.exp_nat_mul] ; push_cast
    calc (k.factorial:ℝ) ≤ Real.exp ((k:ℝ)^2) := hfac
      _ = Real.exp (2 * ((k:ℝ)^2/2)) := by ring_nf
  calc Real.sqrt (k.factorial:ℝ) * Real.exp (-c*M) ≤ Real.exp ((k:ℝ)^2 / 2) * Real.exp (-c*M) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = Real.exp ((k:ℝ)^2/2 + -c*M) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-c*M/2) := Real.exp_le_exp.2 (by linarith)
