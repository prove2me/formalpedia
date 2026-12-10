-- Prove2me | solution 1 for Mata2024.Bridges.exponentialProductOccupationAtRate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:45:14.474792+00:00
-- url     : https://prove2.me/submissions/0472dfc6-c898-460c-a77e-0c43dbad20e1

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (α : ℝ) (hα : 0<α) (g : Ω×ℝ → ℝ)
    (hg : Measurable g) (hI : Integrable g (P.prod (expMeasure α))) :
    (∫ z, g z ∂P.prod (expMeasure α)) =
      α * (∫ ω, ∫ t in Ici (0:ℝ), Real.exp (-α*t)*g (ω,t) ∂volume ∂P) := by
  let μ : Measure (Ω×ℝ) := P.prod volume
  let S : Set (Ω×ℝ) := univ ×ˢ Ici (0:ℝ)
  let k (z : Ω×ℝ) := Real.exp (-α*z.2)*g z
  have hmS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ici
  have hD (z : Ω×ℝ) : (exponentialPDF α z.2).toReal • g z = S.indicator (fun z => α*k z) z := by
    by_cases hz : 0 ≤ z.2
    · have hSz : z ∈ S := ⟨mem_univ _,hz⟩
      rw [indicator_of_mem hSz,exponentialPDF_of_nonneg hz,ENNReal.toReal_ofReal
        (mul_nonneg hα.le (Real.exp_nonneg _))]
      simp only [k,smul_eq_mul,neg_mul]
      ring
    · have hSz : z ∉ S := fun h => hz h.2
      rw [indicator_of_notMem hSz,exponentialPDF_of_neg (lt_of_not_ge hz),ENNReal.toReal_zero,zero_smul]
  have hM : Measurable (fun z : Ω×ℝ => exponentialPDF α z.2) :=
    (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal α)).comp measurable_snd
  have hTop : ∀ᵐ z : Ω×ℝ ∂μ, exponentialPDF α z.2 < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have he : P.prod (expMeasure α) = μ.withDensity (fun z => exponentialPDF α z.2) :=
    prod_withDensity_right (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal α))
  have hr : μ.restrict S = P.prod (volume.restrict (Ici (0:ℝ))) :=
    by simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ:=P) (ν:=volume) univ (Ici (0:ℝ))).symm
  have hk : Integrable k (P.prod (volume.restrict (Ici (0:ℝ)))) := by
    rw [he,integrable_withDensity_iff_integrable_smul' hM hTop] at hI
    simp_rw [hD] at hI
    have H := ((integrable_indicator_iff hmS).mp hI).const_mul α⁻¹
    rw [hr] at H
    simpa only [← mul_assoc,inv_mul_cancel₀ hα.ne',one_mul] using H
  rw [he,integral_withDensity_eq_integral_toReal_smul hM hTop]
  simp_rw [hD]
  rw [integral_indicator hmS,integral_const_mul,hr,integral_prod k hk]
