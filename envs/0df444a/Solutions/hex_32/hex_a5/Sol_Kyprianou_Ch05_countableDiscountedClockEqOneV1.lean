-- Prove2me | solution 1 for Kyprianou.Ch05.countableDiscountedClockEqOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:32:26.909757+00:00
-- url     : https://prove2.me/submissions/7b705add-eb49-4194-b077-3f6856942826

import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_e8.hex_23.Thm_Kyprianou_Ch05_discountedHitPayoffInfV1
import Theorems.hex_57.hex_33.Thm_Kyprianou_Ch05_discountSupOneIffInfZeroV1
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Discounted countable hitting supremum equals one exactly when the
infimum of positive singleton hitting times is zero. -/
theorem solution
    (f : ℝ≥0 → ℝ) (y : ℕ → ℝ) :
    (⨆ j : ℕ, ⨆ t : Ioi (0 : ℝ≥0),
      if f t = y j then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) = 1 ↔
    (⨅ j : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | 0 < t ∧ f t = y j})) = 0 := by
  let T (j : ℕ) : WithTop ℝ≥0 := sInf
    ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ f t = y j})
  have h (j : ℕ) :
      (⨆ t : Ioi (0 : ℝ≥0), if f t = y j then
        ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) =
      if T j = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(ENNReal.toReal (T j)))) := by
    rw [Kyprianou.Ch05.discountedHitPayoffInfV1 f (y j)]
    rfl
  simp only [h]
  exact Kyprianou.Ch05.discountSupOneIffInfZeroV1 T
