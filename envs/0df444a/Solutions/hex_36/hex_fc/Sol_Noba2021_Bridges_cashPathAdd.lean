-- Prove2me | solution 1 for Noba2021.Bridges.cashPathAdd
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:23.408318+00:00
-- url     : https://prove2.me/submissions/e5e65ca6-1332-403b-a5d1-15c665367fb6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (A C : ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0) (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hC : Monotone C) (hC0 : 0 ≤ C 0) (hCr : ∀ t, ContinuousWithinAt C (Ici t) t)
    (q : ℝ) :
    discountedIntegral q (fun t => A t+C t) =
      discountedIntegral q A + discountedIntegral q C := by
  obtain ⟨U,hU0,hU,hUm⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA hA0 hAr
  obtain ⟨S,hS0,hS,hSm⟩ := Noba2021.Bridges.policyRegulatorStieltjes C hC hC0 hCr
  have hZ (t : ℝ) (ht : t < 0) : (U+S) t = 0 := by
    change U t + S t = 0
    rw [hU0 t ht,hS0 t ht,add_zero]
  have hEq : (fun t : ℝ≥0 => (U+S) (t:ℝ)) = fun t => A t + C t := by
    funext t
    change U (t:ℝ) + S (t:ℝ) = A t + C t
    rw [hU t,hS t]
  have hp := (Noba2021.Bridges.atomStieltjesBridge (U+S) hZ).1
  rw [hEq,StieltjesFunction.measure_add,hUm,hSm] at hp
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  change (∫⁻ t, f t ∂(pathMeasure (fun t => A t+C t))) = _
  rw [hp,lintegral_add_measure]
  rfl
