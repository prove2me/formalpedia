-- Prove2me | Definitions.hex_d7.hex_a6.Def_PSubmissionControls
-- name    : PSubmissionControls
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:00:01.293477+00:00
-- url     : https://prove2.me/theorems/d7a63ea0-b411-5919-a5a5-1e086dd9ebd4
-- title:
--   P module Submission.Controls
-- statement:
--   Primitive-root prime counts in dyadic intervals: no lower bound of dyadic form holds for base 4 at any exponent, and Chebyshev's upper bound rules out every exponent a < 1 for all non-square bases other than -1. mvp593/math primitive-roots (Rogerhu12).
-- source:
--   mvp593/math primitive-roots (Apache-2.0; Rogerhu12 credited for exponent one). Retargeted to Lean v4.33.1 / Mathlib 0df444a.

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

end BigOSpeedrun.PrimitiveRoots


