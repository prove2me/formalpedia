-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_finite_horizon_large_jump_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:49:32.274796+00:00
-- url     : https://prove2.me/submissions/cb8371ca-d6a1-47e1-b42e-358969795564

import Theorems.hex_b6.hex_fd.Thm_AvramDividend_Classical_originalLevyNonnegativeStoppedMarkCompensation
import Theorems.hex_eb.hex_35.Thm_AvramDividend_Classical_avram_wave5_02a_actual_source_intrinsic_sfinite_kernel
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [SFinite X.ν] :
    ∃ κ : Kernel Ω (ℝ≥0 × ℝ), IsSFiniteKernel κ ∧
      (∀ w, κ w =
        ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ X.X u w -
          Function.leftLim (fun v : ℝ≥0 => X.X v w) u ≠ 0}).map
          (fun u => (u,X.X u w - Function.leftLim (fun v : ℝ≥0 => X.X v w) u)))) ∧
      ∀ T : ℝ≥0, (∫⁻ w, ∫⁻ p in Iic T ×ˢ (univ : Set ℝ),
        (Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2 ∂(κ w) ∂P) =
          (T : ℝ≥0∞) * ∫⁻ z in Iic (-1 : ℝ), ENNReal.ofReal (-z) ∂X.ν := by
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨κ,hSf,hκ⟩ :=
    AvramDividend.Classical.avram_wave5_02a_actual_source_intrinsic_sfinite_kernel X
  refine ⟨κ,hSf,hκ,?_⟩
  intro T
  let g : ℝ → ℝ≥0∞ := (Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z))
  have hg : Measurable g := measurable_id.neg.ennreal_ofReal.indicator measurableSet_Iic
  let G : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞ := fun p => g p.2
  obtain ⟨μ,hμF,hμ,hcomp⟩ :=
    AvramDividend.Classical.originalLevyNonnegativeStoppedMarkCompensation X T
  have hG : Measurable[𝓕.rightCont.predictable.prod inferInstance] G := hg.comp measurable_snd
  have H := hcomp G hG
  simp_rw [← hκ] at H
  change (∫⁻ w, ∫⁻ p in Iic T ×ˢ (univ : Set ℝ), g p.2 ∂(κ w) ∂P) = _ at H
  rw [H]
  have hMass :
      μ univ = (T : ℝ≥0∞) := by
    rw [hμ univ MeasurableSet.univ]
    change ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P) univ = _
    rw [← Set.univ_prod_univ, Measure.prod_prod, (show P univ = 1 from measure_univ), mul_one]
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_coe_nnreal
  have hMark :
      (∫⁻ z, g z ∂(X.ν.restrict (Iio (0 : ℝ)))) =
      ∫⁻ z in Iic (-1 : ℝ), ENNReal.ofReal (-z) ∂X.ν := by
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    rw [inter_eq_left.mpr (Iic_subset_Iio.mpr (by norm_num : (-1 : ℝ) < 0))]
  letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
  change (∫⁻ p, g p.2 ∂μ.prod (X.ν.restrict (Iio (0 : ℝ)))) = _
  rw [show (fun p : (ℝ≥0 × Ω) × ℝ => g p.2) = fun p => 1 * g p.2 by funext p; simp]
  rw [lintegral_prod_mul (f := fun _ => 1) aemeasurable_const hg.aemeasurable,
    lintegral_const, one_mul, hMass, hMark]
