-- Prove2me | solution 1 for ModPHammingCapacity.bar_lambda_p3_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:34:45.649158+00:00
-- url     : https://prove2.me/submissions/316e021b-6624-4a8c-a721-70c17699b39a

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ModPHammingCapacity

theorem zwNorm_mul (u v : Int × Int) : zwNorm (zwMul u v) = zwNorm u * zwNorm v := by
  simp only [zwNorm, zwMul]; ring

theorem zwNorm_pow11 (m : Nat) : zwNorm (zwPow (1, 1) m) = 1 := by
  induction m with
  | zero => decide
  | succ m ih => simp only [zwPow]; rw [zwNorm_mul, ih]; decide

theorem zwNorm_pow1m (k : Nat) : zwNorm (zwPow (1, -1) k) = 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [zwPow]; rw [zwNorm_mul, ih, pow_succ]; congr 1

theorem zw_assoc (a b c : Int × Int) : zwMul (zwMul a b) c = zwMul a (zwMul b c) := by
  simp only [zwMul, Prod.mk.injEq]; constructor <;> ring

theorem zw_tr_bound (z : Int × Int) : zwTrace z * zwTrace z ≤ 4 * zwNorm z := by
  simp only [zwTrace, zwNorm]; nlinarith [sq_nonneg z.2]

theorem lam_exact (n k : Nat) (hk1 : 1 ≤ k) :
    3 * barLambdaP3 n k = -(zwTrace (zwMul (zwPow (1, 1) (n - k)) (zwPow (1, -1) k))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold barLambdaP3
  generalize hA : zwPow (1, 1) (n - (j + 1)) = A
  have : 3 ∣ zwTrace (zwMul A (zwPow (1, -1) (j + 1))) := by
    simp only [zwPow]
    rw [← zw_assoc]
    generalize zwMul A (zwPow (1, -1) j) = X
    obtain ⟨c, d⟩ := X
    exact ⟨c, by simp only [zwMul, zwTrace]; omega⟩
  obtain ⟨t, ht⟩ := this
  rw [ht]; omega

theorem lam_sq (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    9 * (barLambdaP3 n k * barLambdaP3 n k) ≤ 4 * ((3 ^ k : Nat) : Int) := by
  have h := lam_exact n k hk1
  have hb := zw_tr_bound (zwMul (zwPow (1, 1) (n - k)) (zwPow (1, -1) k))
  rw [zwNorm_mul, zwNorm_pow11, zwNorm_pow1m] at hb
  have e : 9 * (barLambdaP3 n k * barLambdaP3 n k) = (3 * barLambdaP3 n k) * (3 * barLambdaP3 n k) := by ring
  rw [e, h]
  push_cast
  nlinarith

theorem solution (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    9 * (barLambdaP3 n k * barLambdaP3 n k) ≤ 4 * ((3 ^ n : Nat) : Int) := by
  refine Int.le_trans (lam_sq n k hk1 hkn) ?_
  have : 3 ^ k ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have : ((3 ^ k : Nat) : Int) ≤ ((3 ^ n : Nat) : Int) := by exact_mod_cast this
  omega
