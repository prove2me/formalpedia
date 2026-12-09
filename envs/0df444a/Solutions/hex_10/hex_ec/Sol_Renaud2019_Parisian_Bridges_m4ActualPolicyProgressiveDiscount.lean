-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ActualPolicyProgressiveDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:53.738051+00:00
-- url     : https://prove2.me/submissions/060bd223-d067-467a-9abf-293f2ca80ec2

import Theorems.hex_60.hex_ca.Thm_Renaud2019_Parisian_Bridges_m4PolicyPrePostOccupation
import Theorems.hex_9c.hex_68.Thm_Renaud2019_Parisian_Bridges_progressiveOccupationDiscount
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The actual occupation discount is progressive in the original usual
filtration despite the left-continuous convention for dividends. It can
be evaluated at the delayed grid nodes without changing the model. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) :
    IsStronglyProgressive 𝓕 (fun t ω => ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation (riskProcess L x D) t ω).toReal))) := by
  let U := riskProcess L x (rightLimit D)
  have hFrc : 𝓕.rightCont = 𝓕 := by
    ext t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT,hL.2.1 t,iInf_subtype]
    rfl
  have hR : Adapted 𝓕 (rightLimit D) := by
    have H := dividendStrategy_rightLimit_adapted_rightCont D hD
    rw [hFrc] at H
    exact H
  have hu : Adapted 𝓕 U := fun t => (measurable_const.add (L.adapted t)).sub (hR t)
  have hU (ω : Ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun s => U s ω) (Ici t) t :=
    (continuousWithinAt_const.add (L.rightCont ω t)).sub
      (dividendStrategy_rightLimit_rightContinuous D hD ω t)
  have H := Bridges.progressiveOccupationDiscount U hu hU p q
  have hEq : (fun t ω => negativeOccupation (riskProcess L x D) t ω) =
      fun t ω => negativeOccupation U t ω := by
    funext t ω
    exact Bridges.m4PolicyPrePostOccupation L x D hD t ω
  simpa only [hEq] using H
