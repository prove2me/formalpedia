-- Prove2me | Definitions.hex_52.hex_c6.Def_PSubmissionTrustedStatement
-- name    : PSubmissionTrustedStatement
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:59:24.791882+00:00
-- url     : https://prove2.me/theorems/52c6f579-e78d-5cb6-9578-e71dd802b073
-- title:
--   P module Submission.TrustedStatement
-- statement:
--   Primitive-root prime counts in dyadic intervals: no lower bound of dyadic form holds for base 4 at any exponent, and Chebyshev's upper bound rules out every exponent a < 1 for all non-square bases other than -1. mvp593/math primitive-roots (Rogerhu12).
-- source:
--   mvp593/math primitive-roots (Apache-2.0; Rogerhu12 credited for exponent one). Retargeted to Lean v4.33.1 / Mathlib 0df444a.

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Interval.Finset.Nat

namespace BigOSpeedrun.PrimitiveRoots

open scoped Classical

noncomputable section

def Good (b : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ b ∧ orderOf (b : ZMod p) = p - 1

def openPrimes (b : ℤ) (x : ℝ) : Finset ℕ :=
  (Finset.Ioo ⌊x⌋₊ ⌈2 * x⌉₊).filter (Good b)

def Bound (a : ℚ) : Prop :=
  ∀ b : ℤ, b ≠ -1 → ¬ IsSquare b →
    ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ^ (a : ℝ) ≤ ((openPrimes b x).card : ℝ)

end

end BigOSpeedrun.PrimitiveRoots


