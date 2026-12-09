-- Prove2me | solution 1 for Noba2021.Bridges.positiveAverageRetainsClass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:31:43.489265+00:00
-- url     : https://prove2.me/submissions/31b4ed4d-233d-43fb-84a1-4e6e4449cd3a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d0.hex_c1.Thm_Noba2021_Bridges_positiveAverageDerivativeControl
import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Theorems.hex_5b.hex_6f.Thm_Noba2021_Bridges_positiveIntervalAverageSlopes
import Theorems.hex_f2.hex_ba.Thm_Noba2021_Bridges_densityFromLocalLipschitz
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hw : Slopes w β) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    let L : ℝ≥0 := ⟨β,hβ.le⟩
    Cline2 A (deriv A) (deriv (deriv A)) ∧ Slopes A β ∧
      LipschitzWith L A ∧ LipschitzWith (2*L/ε.toNNReal) (deriv A) ∧
      (∀ x, |A x-w x| ≤ 2*β*ε) := by
  dsimp only
  let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
  let L : ℝ≥0 := ⟨β,hβ.le⟩
  have hL (f : ℝ → ℝ) (hf : Slopes f β) : LipschitzWith L f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |f x-f y| ≤ β*|x-y|
    exact (Noba2021.Bridges.controlSlopeConsequences f β hβ.le hf).1 x y
  have H := Noba2021.Bridges.positiveIntervalAverageDerivative w ε (hL w hw).continuous
  have HD := Noba2021.Bridges.positiveAverageDerivativeControl w ε hε L (hL w hw)
  obtain ⟨hS,hErr⟩ := Noba2021.Bridges.positiveIntervalAverageSlopes w β ε hβ.le hε hw
  have ha : LipschitzWith L A := hL A hS
  have hda : LipschitzWith (2*L/ε.toNNReal) (deriv A) := HD.2
  refine ⟨⟨?_,?_,?_,?_⟩,hS,ha,hda,hErr⟩
  · refine ⟨ha.continuous,Noba2021.Bridges.densityFromLocalLipschitz A ha.locallyLipschitz.locallyLipschitzOn,
      β, |A 0|+1,hβ,by positivity,?_⟩
    intro x
    have H₁ := ha.norm_sub_le x 0
    simp only [Real.norm_eq_abs,sub_zero] at H₁
    change |A x| < β*|x|+(|A 0|+1)
    change |A x-A 0| ≤ β*|x| at H₁
    linarith [(abs_sub_abs_le_abs_sub (A x) (A 0)).trans H₁]
  · exact hda.continuous.continuousOn
  · intro x _
    have h := H.1 x
    rw [h.deriv]
    exact h
  · exact Noba2021.Bridges.densityFromLocalLipschitz (deriv A) hda.locallyLipschitz.locallyLipschitzOn
