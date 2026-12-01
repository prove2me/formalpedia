-- Prove2me | solution 1 for AvramDividend.Classical.avram_twoagentA_public_original_finiteband_clock_compensator_identity_20261122
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:46:42.087935+00:00
-- url     : https://prove2.me/submissions/e8189b9b-5120-466d-87ca-abe27a935fa7

import Mathlib
open MeasureTheory Set
open scoped Classical NNReal ENNReal
set_option autoImplicit false

theorem solution
    (T : ℝ≥0) (ν : Measure ℝ) (B : Set ℝ)
    (hBm : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ))
    (hBI : IntegrableOn (fun z : ℝ => z) B ν) :
    let μT : Measure ℝ≥0 :=
      ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal
    (∫ t : ℝ≥0, ∫ z : ℝ,
      (if t ∈ Ioc 0 T ∧ z ∈ B then z else 0)
        ∂(ν.restrict (Iio (0 : ℝ))) ∂μT) =
      (T : ℝ) * (∫ z in B, z ∂ν) := by
  intro μT
  have hinner : ∀ t : ℝ≥0, (∫ z : ℝ, (if t ∈ Ioc 0 T ∧ z ∈ B then z else 0)
      ∂(ν.restrict (Iio (0 : ℝ)))) = (Ioc 0 T).indicator (fun _ => ∫ z in B, z ∂ν) t := by
    intro t
    by_cases ht : t ∈ Ioc 0 T
    · rw [Set.indicator_of_mem ht]
      have : (fun z : ℝ => if t ∈ Ioc 0 T ∧ z ∈ B then z else 0) = B.indicator (fun z => z) := by
        funext z; by_cases hz : z ∈ B <;> simp [ht, hz]
      rw [this, integral_indicator hBm, Measure.restrict_restrict hBm, inter_eq_left.mpr hNeg]
    · rw [Set.indicator_of_notMem ht]
      simp [ht]
  simp_rw [hinner]
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hμ : μT.real (Ioc 0 T) = T := by
    simp only [μT, measureReal_def]
    rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,
      Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc)]
    have : Real.toNNReal ⁻¹' Ioc 0 T ∩ Icc 0 (T : ℝ) = Ioc 0 (T : ℝ) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Icc, Real.toNNReal_pos]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h4⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h1.le, h2⟩
        rw [Real.toNNReal_le_iff_le_coe]; exact h2
    rw [this, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  rw [hμ]
