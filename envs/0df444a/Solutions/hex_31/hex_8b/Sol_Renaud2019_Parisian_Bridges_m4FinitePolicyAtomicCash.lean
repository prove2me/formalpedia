-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FinitePolicyAtomicCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:58.408686+00:00
-- url     : https://prove2.me/submissions/1843effd-165a-4180-9dc1-e86943c6837c

import Theorems.hex_2b.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4ContinuousOccupationDiscount
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An admissible finite-grid strategy with its atomic payment measure has
the exact occupation-discounted objective obtained by summing weighted
dividends at its stopping nodes. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x p q : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D)
    (n : ℕ) (T : Fin n → Ω → ℝ≥0) (d : Fin n → Ω → ℝ)
    (hAtom : ∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) =
      Measure.sum (fun i => ENNReal.ofReal (d i ω) • Measure.dirac (T i ω : ℝ))) :
    occupationPolicyValue L p q x D =
      ∫⁻ ω, ∑ i, ENNReal.ofReal (d i ω) * ENNReal.ofReal (Real.exp
        (-q*(T i ω:ℝ)-p*(negativeOccupation (riskProcess L x D) (T i ω) ω).toReal)) ∂P := by
  unfold occupationPolicyValue
  apply lintegral_congr
  intro ω
  let U := riskProcess L x D
  let W (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t-p*(negativeOccupation U t.toNNReal ω).toReal))
  have hU (ξ : Ω) : Measurable (fun t => U t ξ) :=
    (measurable_const.add ((chat04_levy_joint_time_state_measurable L).comp
      (measurable_id.prodMk measurable_const))).sub
      (hD.2.1.comp (measurable_id.prodMk measurable_const))
  let C (t : ℝ) := ENNReal.ofReal (Real.exp
    (-q*(t.toNNReal:ℝ)-p*(negativeOccupation U t.toNNReal ω).toReal))
  have hC : Measurable C := ((Bridges.m4ContinuousOccupationDiscount U hU p q ω).measurable).comp
    measurable_real_toNNReal
  have he : (∫⁻ t in Ici (0:ℝ), W t ∂dividendMeasure D ω) =
      ∫⁻ t in Ici (0:ℝ), C t ∂dividendMeasure D ω := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := dividendMeasure D ω) measurableSet_Ici] with t ht
    change 0 ≤ t at ht
    simp only [W,C,Real.coe_toNNReal _ ht]
  change (∫⁻ t in Ici (0:ℝ), W t ∂dividendMeasure D ω) = _
  rw [he,hAtom,lintegral_sum_measure,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure,lintegral_dirac' _ hC]
  simp [C,U]
