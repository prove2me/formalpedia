-- Prove2me | solution 1 for Noba2021.lemma5_3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:48:39.465908+00:00
-- url     : https://prove2.me/submissions/f48d8e5a-a576-420f-b632-dc882f44f42b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5a.hex_0c.Thm_Noba2021_Bridges_barrierReserveIntegral
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β a : ℝ) (ha : 0 < a) :
    ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, x ≤ y →
      v M q β a y - v M q β a x =
        ∫ u in x..y, phiUp M q a u + β * phiDown M q a u := by
  intro x hx y hy hxy
  have H := Noba2021.Bridges.barrierReserveIntegral M hM q a x y hq ha hx.1.le hxy hy.2.le
  obtain ⟨hu,hd⟩ := Noba2021.Bridges.exitPayoffsMonotone M q a hq.le
  have h₁ : IntervalIntegrable (phiUp M q a) volume x y := (hu.monotoneOn _).intervalIntegrable
  have h₂ : IntervalIntegrable (phiDown M q a) volume x y := (hd.antitoneOn _).intervalIntegrable
  rw [intervalIntegral.integral_add h₁ (h₂.const_mul β),intervalIntegral.integral_const_mul,← H.1,← H.2]
  unfold v
  ring
