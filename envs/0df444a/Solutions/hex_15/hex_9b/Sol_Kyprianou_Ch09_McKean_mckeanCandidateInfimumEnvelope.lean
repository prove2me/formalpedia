-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckeanCandidateInfimumEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:44:51.396979+00:00
-- url     : https://prove2.me/submissions/76cd2914-c7db-4c45-aef2-a21c49fc81a9

import Theorems.hex_ea.hex_a7.Thm_Kyprianou_Ch09_McKean_unitWeightHingeProperties
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

/-- A finite observed infimum at or below zero gives the McKean
candidate in expected-hinge form. The candidate is continuous,
dominates exercise everywhere, and agrees with it on the exercise side. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (I : Ω → ℝ) (hI : AEMeasurable I μ)
    (hn : ∀ᵐ ω ∂μ, I ω ≤ 0) (K : ℝ) (hK : 0 < K) :
    let m := ∫ ω, Real.exp (I ω) ∂μ
    let z := Real.log (K*m)
    let V := fun x : ℝ => (∫ ω, max (K*m-Real.exp (x+I ω)) 0 ∂μ) / m
    0 < m ∧ m ≤ 1 ∧ Continuous V ∧
      (∀ x : ℝ, max (K-Real.exp x) 0 ≤ V x ∧ V x ≤ K) ∧
      (∀ x : ℝ, x ≤ z → V x = max (K-Real.exp x) 0) ∧
      (∀ x : ℝ, V x = K*(∫ ω, max (1 - (Real.exp x/(K*m))*Real.exp (I ω)) 0 ∂μ)) := by
  intro m z V
  let A := fun ω => Real.exp (I ω)
  let H := fun y : ℝ => ∫ ω, max (1-y*A ω) 0 ∂μ
  have hA : AEMeasurable A μ := Real.measurable_exp.comp_aemeasurable hI
  have hr : ∀ᵐ ω ∂μ, 0 < A ω ∧ A ω ≤ 1 := by
    filter_upwards [hn] with ω hω
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hω⟩
  have hp := Kyprianou.Ch09.McKean.unitWeightHingeProperties μ A hA hr
  obtain ⟨hm, hM, hconv, hLip, hAff, hMajor⟩ := hp
  have hm0 : m ≠ 0 := hm.ne'
  have hkm : 0 < K*m := mul_pos hK hm
  have hAff' (y : ℝ) (hy : y ≤ 1) : H y = 1 - y*m := hAff y hy
  have hMajor' (y : ℝ) : max (1 - y*m) 0 ≤ H y := hMajor y
  have hV (x : ℝ) : V x = K*H (Real.exp x/(K*m)) := by
    have hEq (ω : Ω) :
        max (K*m-Real.exp (x+I ω)) 0 =
          (K*m)*max (1-(Real.exp x/(K*m))*A ω) 0 := by
      rw [mul_max_of_nonneg (1-(Real.exp x/(K*m))*A ω) 0 hkm.le,
        mul_zero, Real.exp_add]
      congr 1
      change K*m-Real.exp x*A ω = _ 
      field_simp [hkm.ne', hm0, hK.ne']
    change (∫ ω, max (K*m-Real.exp (x+I ω)) 0 ∂μ) / m = _
    simp_rw [hEq, integral_const_mul]
    change K*m * H (Real.exp x/(K*m)) / m = _
    field_simp [hm0] <;> ring
  have hVfun : V = fun x => K*H (Real.exp x/(K*m)) := funext hV
  refine ⟨hm,hM,?_,?_,?_,hV⟩
  · rw [hVfun]
    exact continuous_const.mul (hLip.continuous.comp (Real.continuous_exp.div_const _))
  · intro x
    rw [hV]
    constructor
    · have h := mul_le_mul_of_nonneg_left (hMajor' (Real.exp x/(K*m))) hK.le
      rw [mul_max_of_nonneg _ _ hK.le, mul_zero,
        show K * (1 - Real.exp x / (K*m) * m) = K-Real.exp x by
          field_simp [hK.ne', hm0]] at h
      exact h
    · have hI₀ : ∀ᵐ ω ∂μ, ‖max (1-(Real.exp x/(K*m))*A ω) 0‖ ≤ (1 : ℝ) := by
        filter_upwards [hr] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (mul_nonneg (div_nonneg (Real.exp_nonneg _) hkm.le) hω.1.le))
          zero_le_one
      have hH : H (Real.exp x/(K*m)) ≤ 1 := by
        have h := norm_integral_le_of_norm_le_const hI₀
        change ‖H (Real.exp x/(K*m))‖ ≤ _ at h
        have h' : ‖H (Real.exp x/(K*m))‖ ≤ 1 := by simpa [Measure.real_def] using h
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h')
      simpa using mul_le_mul_of_nonneg_left hH hK.le
  · intro x hx
    have hExp : Real.exp x ≤ K*m :=
      (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log hkm)
    have hExpK : Real.exp x ≤ K := hExp.trans (by simpa using mul_le_mul_of_nonneg_left hM hK.le)
    have hArg : Real.exp x/(K*m) ≤ 1 := (div_le_one hkm).mpr hExp
    rw [hV, hAff' _ hArg, max_eq_left (sub_nonneg.mpr hExpK)]
    field_simp [hK.ne', hm0]
