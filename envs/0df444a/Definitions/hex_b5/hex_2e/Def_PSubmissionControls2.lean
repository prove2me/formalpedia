-- Prove2me | Definitions.hex_b5.hex_2e.Def_PSubmissionControls2
-- name    : PSubmissionControls2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:02:50.59225+00:00
-- url     : https://prove2.me/theorems/b52edf2c-82fb-56c5-8f7e-4ba2eaa4b7f1
-- title:
--   P module Submission.Controls (complete)
-- statement:
--   Primitive-root prime counts in dyadic intervals: no lower bound of dyadic form holds for base 4 at any exponent, and Chebyshev's upper bound rules out every exponent a < 1 for all non-square bases other than -1. mvp593/math primitive-roots (Rogerhu12).
-- source:
--   mvp593/math primitive-roots (Apache-2.0; Rogerhu12 credited for exponent one). Retargeted to Lean v4.33.1 / Mathlib 0df444a. Note: PSubmissionControls2 is the complete module (helpers mem_openPrimes, four_not_good, dyadic_card_mul_log_le included); PSubmissionControls inadvertently omitted dyadic_card_mul_log_le.

import Definitions.hex_52.hex_c6.Def_PSubmissionTrustedStatement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace BigOSpeedrun.PrimitiveRoots

open Filter
open scoped Classical Topology

theorem mem_openPrimes {b : ℤ} {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ openPrimes b x ↔ x < (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ Good b p := by
  simp [openPrimes, Nat.floor_lt hx, Nat.lt_ceil, and_assoc]

theorem four_not_good {p : ℕ} (hp : 2 < p) : ¬ Good 4 p := by
  rintro ⟨hprime, hdiv, horder⟩
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two (by omega)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    apply hdiv
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd 4 p).1
    push_cast
    linear_combination 2 * hz
  have hpow : (4 : ZMod p) ^ k = 1 := by
    calc
      (4 : ZMod p) ^ k = ((2 : ZMod p) ^ 2) ^ k := by norm_num
      _ = (2 : ZMod p) ^ (p - 1) := by rw [← pow_mul]; congr 1; omega
      _ = 1 := ZMod.pow_card_sub_one_eq_one htwo
  have hd := Nat.le_of_dvd (by omega : 0 < k) (orderOf_dvd_of_pow_eq_one hpow)
  norm_num at horder
  rw [horder] at hd
  omega

theorem dyadic_card_mul_log_le (b : ℤ) {x : ℝ} (hx : 2 ≤ x) :
    ((openPrimes b x).card : ℝ) * Real.log x ≤ (2 * Real.log 4) * x := by
  have hx0 : 0 ≤ x := by linarith
  have hmem {p : ℕ} (hp : p ∈ openPrimes b x) :=
    (mem_openPrimes hx0).1 hp
  calc
    ((openPrimes b x).card : ℝ) * Real.log x =
        ∑ _p ∈ openPrimes b x, Real.log x := by simp
    _ ≤ ∑ p ∈ openPrimes b x, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log (by linarith) (hmem hp).1.le
    _ ≤ Chebyshev.theta (2 * x) := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.2 ⟨(Nat.le_floor_iff (by positivity)).2 (hmem hp).2.1.le,
          (hmem hp).2.2.1⟩
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
    _ ≤ _ := by
      calc
        Chebyshev.theta (2 * x) ≤ Real.log 4 * (2 * x) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
        _ = (2 * Real.log 4) * x := by ring

end BigOSpeedrun.PrimitiveRoots


