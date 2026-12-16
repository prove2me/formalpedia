-- Prove2me | solution 1 for Gambini2026.val_k_two
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T03:07:34.103451+00:00
-- url     : https://prove2.me/submissions/19c66e85-f427-4189-b418-22a8cbf18adf

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gambini2026

/-- `eS j r` is the `r`-th elementary symmetric value of `0, 1, …, j - 1`
(the coefficient of `t^r` in `∏_{i<j} (1 + i t)`). -/
theorem two_mul_choose_two (m : ℕ) : 2 * (m + 1).choose 2 = (m + 1) * m := by
  induction m with
  | zero => simp only [zero_add, Nat.choose_succ_self, mul_zero]
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

theorem stirling_sub_two_aux (m : ℕ) :
    24 * Nat.stirlingFirst (m + 2) m = (m + 2) * (m + 1) * m * (3 * m + 5) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hC := two_mul_choose_two (m + 1)
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.stirlingFirst_succ_succ,
      Nat.stirlingFirst_succ_self_left]
    calc 24 * ((m + 2) * (m + 1 + 1).choose 2 + Nat.stirlingFirst (m + 2) m)
        = 12 * (m + 2) * (2 * (m + 1 + 1).choose 2) + 24 * Nat.stirlingFirst (m + 2) m := by ring
      _ = (m + 2 + 1) * (m + 1 + 1) * (m + 1) * (3 * (m + 1) + 5) := by rw [hC, ih]; ring

theorem stirling_sub_two (N : ℕ) (hN : 2 ≤ N) :
    24 * Nat.stirlingFirst N (N - 2) = N * (N - 1) * (N - 2) * (3 * N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [Nat.add_sub_cancel, stirling_sub_two_aux,
    show m + 2 - 1 = m + 1 by omega, show 3 * (m + 2) - 1 = 3 * m + 5 by omega]


theorem val_k_two_arch (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a n : ℕ) (ha : 1 ≤ a) (hpa : ¬ p ∣ a)
    (hn : 1 ≤ n) : padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - 2)) = n := by
  have hpr : p.Prime := Fact.out
  set N := a * p ^ n with hNdef
  have hdN : p ∣ N := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) a
  have hpn : p ≤ p ^ n := Nat.le_self_pow (by omega) p
  have hNge : p ≤ N := le_trans hpn (Nat.le_mul_of_pos_left _ (by omega))
  have h24 := stirling_sub_two N (by omega)
  have n1 : ¬ p ∣ N - 1 := fun h => by
    have := Nat.dvd_sub hdN h
    rw [show N - (N - 1) = 1 by omega] at this
    exact hpr.one_lt.ne' (Nat.dvd_one.1 this)
  have n2 : ¬ p ∣ N - 2 := fun h => by
    have := Nat.dvd_sub hdN h
    rw [show N - (N - 2) = 2 by omega] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have n3 : ¬ p ∣ 3 * N - 1 := fun h => by
    have := Nat.dvd_sub (Dvd.dvd.mul_left hdN 3) h
    rw [show 3 * N - (3 * N - 1) = 1 by omega] at this
    exact hpr.one_lt.ne' (Nat.dvd_one.1 this)
  have n24 : ¬ p ∣ 24 := fun h => by
    have hle := Nat.le_of_dvd (by norm_num) h
    revert hpr h
    interval_cases p <;> decide
  have hs : Nat.stirlingFirst N (N - 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h24
    have : 0 < N * (N - 1) * (N - 2) * (3 * N - 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    omega
  have e0 : N ≠ 0 := by omega
  have e1 : N - 1 ≠ 0 := by omega
  have e2 : N - 2 ≠ 0 := by omega
  have e3 : 3 * N - 1 ≠ 0 := by omega
  have key := congrArg (padicValNat p) h24
  rw [padicValNat.mul (by norm_num) hs, padicValNat.eq_zero_of_not_dvd n24, zero_add,
    padicValNat.mul (Nat.mul_ne_zero (Nat.mul_ne_zero e0 e1) e2) e3,
    padicValNat.mul (Nat.mul_ne_zero e0 e1) e2, padicValNat.mul e0 e1,
    padicValNat.eq_zero_of_not_dvd n1, padicValNat.eq_zero_of_not_dvd n2,
    padicValNat.eq_zero_of_not_dvd n3, hNdef, padicValNat.mul (by omega) (by positivity),
    padicValNat.eq_zero_of_not_dvd hpa, padicValNat.prime_pow] at key
  simpa using key

end Gambini2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gambini2026 in
theorem solution (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a n : ℕ) (ha : 1 ≤ a) (hpa : ¬ p ∣ a)
    (hn : 1 ≤ n) : padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - 2)) = n := by
  apply Gambini2026.val_k_two_arch <;> assumption
