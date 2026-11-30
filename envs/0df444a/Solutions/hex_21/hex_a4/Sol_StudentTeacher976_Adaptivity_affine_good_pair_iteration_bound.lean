-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.affine_good_pair_iteration_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:28.434035+00:00
-- url     : https://prove2.me/submissions/a072c9d8-c9aa-4225-95d6-122b9a8c62c5

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

private theorem ratio_pow_le_half (k : ℕ) (hk : 0 < k) :
    (((k : ℝ) - 1) / k) ^ k ≤ (1 / 2 : ℝ) := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hk1 : k = 1
  · simp [hk1]
  have hkbig : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  let a : ℝ := 1 / ((k : ℝ) - 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ a by linarith) k
  have hbig : (2 : ℝ) ≤ (1 + a) ^ k := by
    have hka : (1 : ℝ) ≤ (k : ℝ) * a := by
      dsimp [a]
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hmul : (((k : ℝ) - 1) / k) * (1 + a) = 1 := by
    dsimp [a]
    field_simp [ne_of_gt hkreal, sub_ne_zero.mpr (ne_of_gt hkbig)]
    <;> ring
  have hp := congrArg (fun x : ℝ => x ^ k) hmul
  rw [mul_pow, one_pow] at hp
  have hnon : 0 ≤ (((k : ℝ) - 1) / k) ^ k := by positivity
  nlinarith


theorem solution (n k : ℕ) (hk : 0 < k) (N : ℕ → ℕ)
    (hN : N 0 ≤ 2 ^ n)
    (hstep : ∀ t, k * N (t + 1) ≤ (k - 1) * N t + (k - 1)) :
    N (k * (n + 1)) < k := by
  let rho : ℝ := ((k : ℝ) - 1) / k
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hrho : 0 ≤ rho := by
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (by linarith) hkreal.le
  have hfix : rho * ((k : ℝ) - 1) + rho = (k : ℝ) - 1 := by
    dsimp [rho]
    field_simp
    <;> ring
  have hbound : ∀ t : ℕ, (N t : ℝ) ≤ rho ^ t * N 0 + ((k : ℝ) - 1) := by
    intro t
    induction t with
    | zero =>
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [pow_zero,one_mul]
      linarith
    | succ t ih =>
      have hc : (k : ℝ) * N (t + 1) ≤ ((k : ℝ) - 1) * N t + ((k : ℝ) - 1) := by
        have hcast : (k : ℝ) * N (t + 1) ≤
            ((k - 1 : ℕ) : ℝ) * N t + ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast hstep t
        simpa [Nat.cast_sub (show 1 ≤ k by omega)] using hcast
      have hrnew : (N (t + 1) : ℝ) ≤ rho * N t + rho := by
        dsimp [rho]
        apply (mul_le_mul_iff_left₀ hkreal).mp
        field_simp at *
        nlinarith
      calc
        (N (t + 1) : ℝ) ≤ rho * N t + rho := hrnew
        _ ≤ rho * (rho ^ t * N 0 + ((k : ℝ) - 1)) + rho :=
          add_le_add (mul_le_mul_of_nonneg_left ih hrho) le_rfl
        _ = rho ^ (t + 1) * N 0 + ((k : ℝ) - 1) := by
          rw [pow_succ,mul_add,add_assoc,hfix]
          ring
  have hbase : rho ^ k ≤ (1 / 2 : ℝ) := ratio_pow_le_half k hk
  have hpow : rho ^ (k * (n + 1)) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hrho _) hbase _
  have hNreal : (N 0 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hN
  have hsmall : (N (k * (n + 1)) : ℝ) ≤ 1 / 2 + ((k : ℝ) - 1) := by
    calc
      (N (k * (n + 1)) : ℝ) ≤ rho ^ (k * (n + 1)) * N 0 + ((k : ℝ) - 1) := hbound _
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n + ((k : ℝ) - 1) :=
        add_le_add (mul_le_mul hpow hNreal (by positivity) (by positivity)) le_rfl
      _ = 1 / 2 + ((k : ℝ) - 1) := by rw [pow_succ,div_pow]; field_simp; ring
  have hlt : (N (k * (n + 1)) : ℝ) < k := by linarith
  exact_mod_cast hlt
