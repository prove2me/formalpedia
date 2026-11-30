-- Prove2me | solution 1 for Kyprianou.Ch06.positiveRateClockRealExponentialLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:39:29.414679+00:00
-- url     : https://prove2.me/submissions/00256e95-e7d6-456b-a1fc-b7c3301b6e0c

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_83.hex_81.Thm_Kyprianou_Ch06_exponentialSurvivalFiniteAlmostSurely
import Theorems.hex_84.hex_2c.Thm_Kyprianou_Ch01_exponentialRateSurvival

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false


/-- Positive-rate extended clocks with exponential tails have the real exponential law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → WithTop NNReal) (hT : AEMeasurable T P)
    (rate : Real) (hr : 0 < rate)
    (h : ∀ t : NNReal,
      P {w | (t : WithTop NNReal) < T w} =
        ENNReal.ofReal (Real.exp (-(rate * (t : Real))))) :
    P.map (fun w => (((T w).untopD (0 : NNReal) : NNReal) : Real)) = expMeasure rate := by
  let f : Omega → Real := fun w => ((T w).untopD (0 : NNReal) : NNReal)
  have hf : AEMeasurable f P := by
    exact ((measurable_id.untopD (0 : NNReal)).coe_nnreal_real).comp_aemeasurable hT
  have hfin : ∀ᵐ w ∂P, T w ≠ ⊤ := by
    rw [ae_iff]
    simpa only [not_not] using
      Kyprianou.Ch06.exponentialSurvivalFiniteAlmostSurely P T rate hr h
  let μ := P.map f
  let _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hf
  let _ : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hr
  have htail (r : Real) (hr0 : 0 ≤ r) :
      μ (Ioi r) = expMeasure rate (Ioi r) := by
    have he : f ⁻¹' Ioi r =ᵐ[P]
        {w | (r.toNNReal : WithTop NNReal) < T w} := by
      filter_upwards [hfin] with w hw
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hw
      change (r < (↑((T w).untopD (0 : NNReal)) : Real)) =
        ((r.toNNReal : WithTop NNReal) < T w)
      rw [← hu, WithTop.untopD_coe, WithTop.coe_lt_coe]
      exact propext (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0])
    change (P.map f) (Ioi r) = _
    rw [Measure.map_apply_of_aemeasurable hf measurableSet_Ioi, measure_congr he, h]
    rw [Real.coe_toNNReal r hr0]
    have hs := Kyprianou.Ch01.exponentialRateSurvival rate r hr hr0
    change (expMeasure rate (Ioi r)).toReal = _ at hs
    rw [← hs, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hv0 : expMeasure rate (Ioi (0 : Real)) = 1 := by
    have hs := Kyprianou.Ch01.exponentialRateSurvival rate 0 hr le_rfl
    change (expMeasure rate (Ioi 0)).toReal = _ at hs
    rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure rate) (Ioi 0)), hs]
    simp
  have h0 : μ (Ioi (0 : Real)) = 1 := (htail 0 le_rfl).trans hv0
  change μ = expMeasure rate
  apply Measure.ext_of_Iic
  intro r
  have hall : μ (Ioi r) = expMeasure rate (Ioi r) := by
    by_cases hr0 : 0 ≤ r
    · exact htail r hr0
    · have hs : Ioi (0 : Real) ⊆ Ioi r :=
        fun _ hx => lt_trans (lt_of_not_ge hr0) hx
      have hμ : μ (Ioi r) = 1 :=
        le_antisymm (by simpa using measure_mono (μ := μ) (subset_univ (Ioi r)))
          (by rw [← h0]; exact measure_mono hs)
      have hν : expMeasure rate (Ioi r) = 1 :=
        le_antisymm (by simpa using measure_mono (μ := expMeasure rate) (subset_univ (Ioi r)))
          (by rw [← hv0]; exact measure_mono hs)
      exact hμ.trans hν.symm
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), hall]
  simp
