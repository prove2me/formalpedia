-- Prove2me | solution 1 for Mata2024.Bridges.mixedGUBVRepresentsHres
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:47:43.996046+00:00
-- url     : https://prove2.me/submissions/49d8cf87-f486-43d0-9aa6-20c2a77e9c6a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_67.hex_2c.Thm_Mata2024_Bridges_ubvTopWeakStrict
import Theorems.hex_45.hex_73.Thm_Mata2024_Bridges_upperKillMinFormula
import Theorems.hex_48.hex_26.Thm_Mata2024_Bridges_rawShiftedLowerClockContinuity
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : ¬ BV M) (α b r β p x : ℝ) (hx : x∈Ioc 0 b) (w : ℝ→ℝ) :
    mixedG M α r β b p w x = β-Hres M α b (fun y => β*α-r*mixedSlope w p y) x := by
  let f (y : ℝ) := β*α-r*mixedSlope w p y
  have E : ∀ᵐ ω ∂P, weakBelow (upper M b x) 0 ω = strictBelow (upper M b x) 0 ω := by
    have H := Mata2024.Bridges.ubvTopWeakStrict M hBV b (hx.1.trans_le hx.2)
    have J := Mata2024.Bridges.rawShiftedLowerClockContinuity M hM x hx.1
    filter_upwards [H,J] with ω ho hJ
    have K := Mata2024.Bridges.upperKillMinFormula M b x hx.2 ω
    rw [K.1,K.2,ho,hJ.2]
  have HE : occupation P α (upper M b x) (weakBelow (upper M b x) 0) f =
      occupation P α (upper M b x) (strictBelow (upper M b x) 0) f := by
    unfold occupation
    apply integral_congr_ae
    filter_upwards [E] with ω ho
    simp only [ho]
  unfold mixedG Hres
  change β-((1-p)*occupation P α (upper M b x) _ f+p*occupation P α (upper M b x) _ f) = _
  rw [HE]
  ring
