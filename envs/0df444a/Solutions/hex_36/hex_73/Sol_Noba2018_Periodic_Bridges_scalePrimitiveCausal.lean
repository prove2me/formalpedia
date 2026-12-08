-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scalePrimitiveCausal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:40:43.566485+00:00
-- url     : https://prove2.me/submissions/2f7e05c5-70c0-47aa-a0e5-0c506738e32b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem solution (A : ℝ → ℝ)
    (hA0 : ∀ x < 0, A x = 0) (hAp : ∀ x ≥ 0, 0 ≤ A x)
    (hAm : MonotoneOn A (Ici 0)) :
    Monotone A ∧ (∀ x, 0 ≤ A x) ∧ (∀ x < 0, Wbar A x = 0) ∧
      (∀ x, 0 ≤ Wbar A x) := by
  have hn (x : ℝ) : 0 ≤ A x := by
    by_cases h : x < 0
    · simp [hA0 x h]
    · exact hAp x (le_of_not_gt h)
  have hm : Monotone A := by
    intro x y hxy
    by_cases h : x < 0
    · rw [hA0 x h]
      exact hn y
    · exact hAm (mem_Ici.mpr (le_of_not_gt h)) (mem_Ici.mpr ((le_of_not_gt h).trans hxy)) hxy
  have hU0 (x : ℝ) (hx : x < 0) : Wbar A x = 0 := by
    have H : EqOn A (fun _ => 0) (Ioo x (0 : ℝ)) := fun y hy => hA0 y hy.2
    unfold Wbar
    rw [intervalIntegral.integral_of_ge hx.le,integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo H,integral_zero,neg_zero]
  refine ⟨hm,hn,hU0,?_⟩
  intro x
  by_cases hx : x < 0
  · rw [hU0 x hx]
  · exact intervalIntegral.integral_nonneg (le_of_not_gt hx) (fun y _ => hn y)
