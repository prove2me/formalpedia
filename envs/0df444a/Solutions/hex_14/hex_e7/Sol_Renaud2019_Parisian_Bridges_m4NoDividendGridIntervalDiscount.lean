-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4NoDividendGridIntervalDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:12:07.216339+00:00
-- url     : https://prove2.me/submissions/cebd279a-6e76-430f-b9d0-1df777e5a2be

import Theorems.hex_ed.hex_89.Thm_Renaud2019_Parisian_Bridges_shiftedNegativeOccupation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- On a cash-free grid interval, the realized discount is the prior
discount times the kernel evaluated at the post-payment reserve. The
left-continuous reserve at the initial node need not equal that
post-payment reserve: zero elapsed time does not affect occupation. -/
theorem solution (f X : ℝ≥0 → ℝ) (hf : Measurable f) (s h : ℝ≥0)
    (z p q : ℝ)
    (hLocal : ∀ t, 0 < t → t ≤ h → f (s+t) = z+X t) :
    ENNReal.ofReal (Real.exp (-q*(s+h:ℝ≥0)-p*(negativeOccupation (fun t (_ : Unit) => f t) (s+h) ()).toReal)) =
      ENNReal.ofReal (Real.exp (-q*s-p*(negativeOccupation (fun t (_ : Unit) => f t) s ()).toReal)) *
      ENNReal.ofReal (Real.exp (-q*h-p*(negativeOccupation (fun t (_ : Unit) => z+X t) h ()).toReal)) := by
  have H := Bridges.shiftedNegativeOccupation f hf s h
  have hO : negativeOccupation (fun t (_ : Unit) => f (s+t)) h () =
      negativeOccupation (fun t (_ : Unit) => z+X t) h () := by
    unfold negativeOccupation
    congr 1
    ext t
    change (0 < t ∧ t ≤ (h:ℝ) ∧ f (s+t.toNNReal) < 0) ↔
      (0 < t ∧ t ≤ (h:ℝ) ∧ z+X t.toNNReal < 0)
    constructor <;> rintro ⟨ht,hh,hn⟩ <;> refine ⟨ht,hh,?_⟩
    · rwa [hLocal t.toNNReal (Real.toNNReal_pos.mpr ht) (Real.toNNReal_le_iff_le_coe.mpr hh)] at hn
    · rwa [hLocal t.toNNReal (Real.toNNReal_pos.mpr ht) (Real.toNNReal_le_iff_le_coe.mpr hh)]
  rw [hO] at H
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  congr 2
  push_cast
  linear_combination -p * H
