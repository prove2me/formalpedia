-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.weighted_negative_tilt_analytic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:53:19.012371+00:00
-- url     : https://prove2.me/submissions/c63410ee-0c11-4118-af15-f5b548996678

import Theorems.hex_71.hex_00.Thm_Kyprianou_Ch08_StageB_negative_support_real_mgf_analytic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08.StageB
open scoped ENNReal

/-- A nonnegative integrable weighting of a nonpositive mark has a real-analytic
    exponential transform on the positive-tilt halfline. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (k f : Ω → ℝ) (hk : Measurable k) (hkn : 0 ≤ k) (hIk : Integrable k P)
    (hm : AEMeasurable f P) (hNeg : f ≤ᵐ[P] 0) :
    AnalyticOnNhd ℝ (fun c => ∫ w, k w * Real.exp (c * f w) ∂P) (Ioi 0) := by
  let ν := P.withDensity (fun w => ENNReal.ofReal (k w))
  have hnE : ∀ᵐ w ∂P, 0 ≤ k w := ae_of_all P hkn
  letI : IsFiniteMeasure ν := ⟨by
    rw [show ν univ = ∫⁻ w, ENNReal.ofReal (k w) ∂P by
      exact (withDensity_apply _ MeasurableSet.univ).trans (by rw [Measure.restrict_univ])]
    exact (hasFiniteIntegral_iff_ofReal hnE).mp hIk.2⟩
  have habs : ν ≪ P := withDensity_absolutelyContinuous P _
  have ha := negative_support_real_mgf_analytic ν f (hm.mono_ac habs) (habs.ae_le hNeg)
  have hEq (c : ℝ) : (∫ w, Real.exp (c * f w) ∂ν) =
      ∫ w, k w * Real.exp (c * f w) ∂P := by
    rw [show ν = P.withDensity (fun w => ENNReal.ofReal (k w)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal
        (ae_of_all P fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all P fun w => by simp [ENNReal.toReal_ofReal (hkn w),smul_eq_mul]
  simpa only [hEq] using ha
