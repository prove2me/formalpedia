-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateMeasureEqOfLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:42:32.361897+00:00
-- url     : https://prove2.me/submissions/f95a78f3-0198-4601-9f24-158269dbcf1a

import Mathlib
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_ee.hex_cd.Thm_Kyprianou_Ch05_bivariateTiltMarginalEqV1
open Kyprianou.Ch05
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (mu nu : Measure (ℝ × ℝ))
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hLap : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂nu) : mu = nu := by
  apply Measure.ext_prod
  intro A B hA hB
  let muB := (mu.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  let nuB := (nu.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  have heq : muB = nuB := by
    apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
    · intro a ha
      dsimp only [muB]
      rw [lintegral_map (by fun_prop) measurable_fst]
      have hle : (∫⁻ z in Prod.snd ⁻¹' B, ENNReal.ofReal (Real.exp (-a*z.1)) ∂mu) ≤ ∫⁻ _z, (1 : ENNReal) ∂mu := by
        calc
          _ ≤ ∫⁻ _z in Prod.snd ⁻¹' B, (1 : ENNReal) ∂mu := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_of_ae hmu] with z hz
            apply ENNReal.ofReal_le_iff_le_toReal (by simp) |>.2
            simp only [ENNReal.toReal_one,Real.exp_le_one_iff]
            nlinarith [mul_nonneg ha.le hz.1]
          _ ≤ _ := by rw [lintegral_const,lintegral_const]; simp only [one_mul]; exact Measure.restrict_le_self _
      exact hle.trans_lt (by simp [measure_lt_top])
    · intro a ha
      dsimp only [muB,nuB]
      rw [lintegral_map (by fun_prop) measurable_fst,lintegral_map (by fun_prop) measurable_fst]
      have h := congrArg (fun m : Measure ℝ => m B) (bivariateTiltMarginalEqV1 mu nu hmu hLap a ha)
      rw [Measure.map_apply measurable_snd hB,Measure.map_apply measurable_snd hB,
        withDensity_apply _ (measurable_snd hB),withDensity_apply _ (measurable_snd hB)] at h
      exact h
  have h := congrArg (fun m : Measure ℝ => m A) heq
  dsimp only [muB,nuB] at h
  rw [Measure.map_apply measurable_fst hA,Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA),Measure.restrict_apply (measurable_fst hA)] at h
  exact h
