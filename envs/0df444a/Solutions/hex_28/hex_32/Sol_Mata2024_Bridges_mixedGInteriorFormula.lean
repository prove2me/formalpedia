-- Prove2me | solution 1 for Mata2024.Bridges.mixedGInteriorFormula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:18.684003+00:00
-- url     : https://prove2.me/submissions/f6ce9935-a179-46d9-825d-f4857cd08434

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_9e.hex_c0.Thm_Mata2024_Bridges_mixedCostPayoffData
import Theorems.hex_98.hex_b2.Thm_Mata2024_Bridges_upperExitOccupationRenewal
import Theorems.hex_4a.hex_a9.Thm_Mata2024_Bridges_exitOccupationConstantDiscount
import Theorems.hex_6b.hex_65.Thm_Mata2024_Bridges_mixedSlopeExitOccupation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α b x r β p : ℝ) (hα : 0 < α) (hr : 0 < r) (hβ : 0 < β) (hx : x∈Ioo 0 b)
    (w : ℝ → ℝ) (hw : Payoff w α r β) (hp : p∈Icc 0 1)
    (hTop : mixedG M α r β b p w b=1) :
    mixedG M α r β b p w x =
      phiUp M α b x+β*phiDown M α b x+r*exitOccupation M α b x (rightSlope w) := by
  let f (y : ℝ) := β*α-r*mixedSlope w p y
  obtain ⟨hM',hm,hB⟩ := Mata2024.Bridges.mixedCostPayoffData α r β hr w hw p hp
  have H (weak : Bool) :=
    Mata2024.Bridges.upperExitOccupationRenewal M hM α (β*α) b x hα (mul_nonneg hβ.le hα.le)
      hx f hm hB weak
  have H0 := H false
  have H1 := H true
  dsimp only [mixedG] at hTop ⊢
  simp only [f,Bool.false_eq_true,if_false] at H0
  simp only [f,if_true] at H1
  rw [H0,H1]
  have hDisc := Mata2024.Bridges.exitOccupationConstantDiscount M α b x hα hx
  have hSlope := Mata2024.Bridges.mixedSlopeExitOccupation M hM α b x r β hα hr hβ hx.1 w hw p hp
  rw [hSlope,hDisc]
  have ht := congrArg (fun z : ℝ => phiUp M α b x * z) hTop
  nlinarith [ht]
