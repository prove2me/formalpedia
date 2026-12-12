-- Prove2me | Definitions.hex_1e.hex_3c.Def_V2T19_LiouvilleCore
-- name    : V2T19_LiouvilleCore
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T00:28:43.695668+00:00
-- url     : https://prove2.me/theorems/1e3cdc76-3442-5f53-80c4-51efc2e1d9a8
-- title:
--   V2T19_LiouvilleCore
-- statement:
--   [H, Ch.5] lam + conv_pp (Liouville core)

import Mathlib

theorem ite_eq_left {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.omega

namespace TernaryGoldbach.Prelim

noncomputable def lam : ArithmeticFunction ℝ := ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

theorem lam_mult : lam.IsMultiplicative := isMultiplicative_liouville.intCast

theorem lam_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : lam (p ^ k) = (-1) ^ k := by
  rw [lam, intCoe_apply, liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  push_cast; ring


theorem conv_pp (F G : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F * G) (p ^ k) = ∑ i ∈ range (k + 1), F (p ^ i) * G (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b), Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (by have := mem_range.1 hi; omega) hp.pos]

theorem sum_neg_one_pow (k : ℕ) : ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 hk
      rw [ite_eq_left hk, ite_eq_right this, pow_succ, hk.neg_one_pow]; ring
    · have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      rw [ite_eq_right hk, ite_eq_left this, pow_succ, (Nat.not_even_iff_odd.1 hk).neg_one_pow]; ring

end TernaryGoldbach.Prelim


