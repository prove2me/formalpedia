-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_terminal_esscher_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:20:05.858582+00:00
-- url     : https://prove2.me/submissions/ed740282-320a-4318-a1de-f3916f046dc2

import Theorems.hex_5a.hex_fe.Thm_LoeffenRenaud2010_Bridges_weighted_nonpositive_laplace_right_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hτ : Measurable (ruinTime X x D))
    (hY : Measurable (LoeffenRenaud2010.terminalSurplus X x D))
    (hneg : ∀ w, ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) P) :
    HasDerivWithinAt
      (fun θ : ℝ => ∫ w, if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-q*(ruinTime X x D w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w) ∂P)
      (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 D w ∂P) (Ici 0) 0 := by
  letI : IsProbabilityMeasure P := X.isProbability
  let T (w : Ω) : ℝ≥0∞ := ruinTime X x D w
  let Y (w : Ω) := if T w = ⊤ then 0 else LoeffenRenaud2010.terminalSurplus X x D w
  let a (w : Ω) := if T w = ⊤ then 0 else Real.exp (-q * (T w).toReal)
  have he : MeasurableSet {w | T w = ⊤} := hτ (measurableSet_singleton _)
  have hYm : Measurable Y := Measurable.ite he measurable_const hY
  have ha : Measurable a := Measurable.ite he measurable_const
    (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hτ).const_mul (-q)))
  have hb (w : Ω) : Y w ≤ 0 := by
    by_cases H : T w = ⊤
    · simp [Y,H]
    · simpa [Y,H] using hneg w H
  have hu (w : Ω) : a w ∈ Icc 0 1 := by
    by_cases H : T w = ⊤
    · simp [a,H]
    · refine ⟨by simp [a,H,Real.exp_nonneg],?_⟩
      simp only [a,H,if_false,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg
  have hD : LoeffenRenaud2010.discountedTerminal X q x 0 1 D = fun w => a w * Y w := by
    funext w
    change (if T w = ⊤ then 0 else
      Real.exp (-q*(T w).toReal)*(0+1*LoeffenRenaud2010.terminalSurplus X x D w)) = _
    by_cases H : T w = ⊤ <;> simp [H,a,Y]
  have hF (θ : ℝ) (w : Ω) :
      (if T w = ⊤ then 0 else Real.exp (-q*(T w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w)) =
       a w * Real.exp (θ*Y w) := by
    by_cases H : T w = ⊤ <;> simp [H,a,Y,Real.exp_add]
  change HasDerivWithinAt (fun θ : ℝ => ∫ w, if T w = ⊤ then 0 else
    Real.exp (-q*(T w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w) ∂P) _ _ _
  simp_rw [hF,hD]
  exact LoeffenRenaud2010.Bridges.weighted_nonpositive_laplace_right_derivative P Y a hYm ha
    (ae_of_all _ hb) (ae_of_all _ hu) (hD ▸ hI)
