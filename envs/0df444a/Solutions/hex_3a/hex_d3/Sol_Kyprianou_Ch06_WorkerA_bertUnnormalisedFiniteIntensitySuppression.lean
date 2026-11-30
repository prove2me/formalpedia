-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertUnnormalisedFiniteIntensitySuppression
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:13:49.84941+00:00
-- url     : https://prove2.me/submissions/1b08ec67-2f81-484f-9c13-810a9170d36e

import Theorems.hex_56.hex_eb.Thm_Kyprianou_Ch06_WorkerA_bertFinitePositiveIntensityNormalisation
import Theorems.hex_d7.hex_8c.Thm_Kyprianou_Ch06_WorkerA_bertSignedFiniteIntensitySuppression
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Exponential suppression in terms of unnormalised finite positive intensities. -/
theorem solution (mu nu : Measure Real) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hm : ∀ᵐ x ∂mu, 0 < x) (hn : ∀ᵐ x ∂nu, 0 < x)
    (B : Real → Real)
    (hB : ∀ᵐ x ∂mu,
      (Real.exp 1 - 1) * (∫⁻ u, ENNReal.ofReal (min x u) ∂mu).toReal -
      (1-Real.exp (-1)) * (∫⁻ u, ENNReal.ofReal (min x u) ∂nu).toReal ≤ -B x*x) :
    KSATSingleFlip.Connect.compoundPoisson (mu + nu.map (fun x : Real => -x)) (Ioi 0) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp 1 * Real.exp (-B x)) ∂mu := by
  obtain ⟨r,F,hF,hFp,hr,hmF⟩ :=
    Kyprianou.Ch06.WorkerA.bertFinitePositiveIntensityNormalisation mu hm
  obtain ⟨s,G,hG,hGp,hs,hnG⟩ :=
    Kyprianou.Ch06.WorkerA.bertFinitePositiveIntensityNormalisation nu hn
  letI := hF
  letI := hG
  by_cases hz : r = 0
  · have hmu : mu = 0 := by simpa [hz] using hmF
    have h := Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensitySuppression F G hFp
      (hGp.mono fun _ h => h.le) (0 : NNReal) s (fun _ => 0) (by
        filter_upwards with x
        have hp : 0 ≤ 1-Real.exp (-1) := by
          have he := Real.exp_le_one_iff.mpr (show (-1 : Real) ≤ 0 by norm_num)
          linarith
        simp only [NNReal.coe_zero,zero_mul,zero_sub,neg_zero]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg s.coe_nonneg hp) ENNReal.toReal_nonneg))
    simpa [hmu,hnG] using h
  have hBs : ∀ᵐ x ∂F,
      (r : Real) * (Real.exp 1-1) * (∫⁻ u, ENNReal.ofReal (min x u) ∂F).toReal -
      (s : Real) * (1-Real.exp (-1)) * (∫⁻ u, ENNReal.ofReal (min x u) ∂G).toReal ≤ -B x*x := by
    rw [hmF] at hB
    have hr0 : (r : ENNReal) ≠ 0 := by
      intro he
      apply hz
      simpa using he
    rw [ae_iff,Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hB
    have hB' : ∀ᵐ x ∂F,
        (Real.exp 1 - 1) * (∫⁻ u, ENNReal.ofReal (min x u) ∂((r : ENNReal) • F)).toReal -
        (1-Real.exp (-1)) * (∫⁻ u, ENNReal.ofReal (min x u) ∂nu).toReal ≤ -B x*x :=
      ae_iff.mpr (hB.resolve_left hr0)
    filter_upwards [hB'] with x hx
    rw [hnG,lintegral_smul_measure,lintegral_smul_measure,
      smul_eq_mul,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.coe_toReal,ENNReal.coe_toReal] at hx
    convert hx using 1 <;> ring
  have h := Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensitySuppression F G hFp
    (hGp.mono fun _ h => h.le) r s B hBs
  rw [hmF,hnG,lintegral_smul_measure,smul_eq_mul]
  exact h
