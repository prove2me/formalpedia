-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scaleTailReflection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:29:28.470791+00:00
-- url     : https://prove2.me/submissions/59cc09d8-de4f-4690-a80c-6d930960cbd8

import Mathlib

open MeasureTheory Set

theorem solution (V : ℝ → ℝ) (h0 : ∀ y < 0, V y = 0)
    (hc : ContinuousOn V (Ici 0)) (x b : ℝ) :
    IntegrableOn (fun y => V (x-y)) (Ioi b) ∧
      (∫ y in Ioi b, V (x-y)) = ∫ y in (0 : ℝ)..(x-b), V y := by
  let h : ℝ → ℝ := fun y => x-y
  have hm : MeasurePreserving h volume volume :=
    volume.measurePreserving_sub_left x
  have he : MeasurableEmbedding h := by
    have hg := ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft x)).measurableEmbedding
    change MeasurableEmbedding (fun y : ℝ => x + -y) at hg
    simpa only [h, sub_eq_add_neg] using hg
  have hp : h ⁻¹' Iio (x-b) = Ioi b := by
    ext y
    simp only [mem_preimage,mem_Iio,mem_Ioi,h]
    constructor <;> intro hy <;> linarith
  by_cases hx : x-b ≤ 0
  · have htail : EqOn (fun y => V (x-y)) (fun _ => 0) (Ioi b) :=
      fun y hy => h0 _ (by have := mem_Ioi.mp hy; linarith)
    refine ⟨(integrableOn_congr_fun htail measurableSet_Ioi).mpr integrableOn_zero, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi htail, integral_zero,
      intervalIntegral.integral_of_ge hx]
    suffices hv : (∫ y in Ioc (x-b) 0, V y) = 0 by rw [hv, neg_zero]
    rw [← integral_indicator measurableSet_Ioc]
    trans ∫ _ : ℝ, (0 : ℝ)
    swap
    · exact integral_zero ℝ ℝ
    apply integral_congr_ae
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne] with y hy
    by_cases hy' : y ∈ Ioc (x-b) 0
    · simp only [indicator_of_mem hy', h0 y (lt_of_le_of_ne hy'.2 hy)]
    · simp [indicator_of_notMem hy']
  · have hpos : 0 < x-b := lt_of_not_ge hx
    have hs : IntegrableOn V (Ioc 0 (x-b)) := (hc.mono (fun z hz => hz.1 : Icc 0 (x-b) ⊆ Ici 0)).integrableOn_Icc.mono_set
      (Ioc_subset_Icc_self : Ioc 0 (x-b) ⊆ Icc 0 (x-b))
    have hland : IntegrableOn V (Iio (x-b)) := by
      have ho : IntegrableOn V (Iio 0) := (integrableOn_congr_fun h0 measurableSet_Iio).mpr integrableOn_zero
      have hc' : IntegrableOn V (Icc 0 (x-b)) := (hc.mono (fun z hz => hz.1 : Icc 0 (x-b) ⊆ Ici 0)).integrableOn_Icc
      exact (ho.union hc').mono_set (fun y hy =>
        if hy' : y < 0 then Or.inl hy' else Or.inr ⟨le_of_not_gt hy', hy.le⟩)
    refine ⟨by rw [← hp]; exact (hm.integrableOn_comp_preimage he).2 hland, ?_⟩
    rw [← hp, hm.setIntegral_preimage_emb he, intervalIntegral.integral_of_le hpos.le]
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x-b := compl_mem_ae_iff.mpr (measure_singleton (x-b))
    have hz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne,hz] with y hy hzy
    by_cases hyl : y < 0
    · simp [indicator, h0 y hyl]
    · have hyp : 0 < y := lt_of_le_of_ne (le_of_not_gt hyl) hzy.symm
      have heq : y < x-b ↔ y ≤ x-b := ⟨le_of_lt, fun h => lt_of_le_of_ne h hy⟩
      simp [indicator, hyp, heq]
