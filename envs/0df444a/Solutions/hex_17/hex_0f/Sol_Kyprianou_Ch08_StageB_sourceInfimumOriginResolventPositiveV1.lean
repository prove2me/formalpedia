-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceInfimumOriginResolventPositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:49:47.126245+00:00
-- url     : https://prove2.me/submissions/5b80a90d-118a-4686-b1a1-cc23d5d951bc

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_60.hex_79.Thm_Kyprianou_Ch08_StageB_normalizedDiscountedPositiveTimeProbabilityV1
import Theorems.hex_80.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceJointMeasurableInfimumReflectionVersionV1
import Theorems.hex_20.hex_6e.Thm_Kyprianou_Ch08_StageB_sourceReflectedOriginCdfAtProbabilityClockV1
import Theorems.hex_48.hex_3a.Thm_Kyprianou_Ch08_StageB_sourceSuppliedDownwardTransformPositiveV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem originReflectNonnegative {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ reflectAtInf X 0 t ω := by
  filter_upwards [hX.cadlag_ae] with ω hω
  intro t
  let f : ℝ≥0 → ℝ := fun s => X s ω
  have hn : IsCadlag (fun s => -f s) := by
    intro r
    obtain ⟨l,hl⟩ := (hω r).2
    exact ⟨(hω r).1.neg,⟨-l,hl.neg⟩⟩
  obtain ⟨b,hb⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -f s) hn t
  let A : Set ℝ := {z | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}
  have hB : BddBelow A := by
    refine ⟨-b,?_⟩
    rintro z ⟨s,hs,rfl⟩
    have h : -f s ≤ b := hb ⟨s,hs,rfl⟩
    linarith only [h]
  change 0 ≤ f t - min (sInf A) (-0)
  exact sub_nonneg.mpr ((min_le_left _ _).trans (csInf_le hB ⟨t,le_rfl,rfl⟩))

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q : ℝ) (hq : 0 < q) :
    IsResolvent P (reflectAtInf D.X 0) q
      ((volume.restrict (Ici 0)).withDensity (fun y =>
        ENNReal.ofReal (Phi ψ q / q * Real.exp (-(Phi ψ q) * y)))) := by
  classical
  obtain ⟨ν,hνP,hν⟩ := normalizedDiscountedPositiveTimeProbabilityV1 q hq
  letI : IsProbabilityMeasure ν := hνP
  obtain ⟨Y,hY,hYE⟩ := sourceJointMeasurableInfimumReflectionVersionV1 P D.X D.levy 0 le_rfl
  let φ := Phi ψ q
  have hφ : 0 < φ := (sourceSuppliedDownwardTransformPositiveV1 Ω P D ψ W hψ hW q 0 hq).1
  let V := (ν.prod P).map (Function.uncurry Y)
  letI : IsProbabilityMeasure V := Measure.isProbabilityMeasure_map hY.aemeasurable
  letI : IsProbabilityMeasure (expMeasure φ) := isProbabilityMeasure_expMeasure hφ
  have hV (B : Set ℝ) (hB : MeasurableSet B) : V B = ∫⁻ t, P {ω | Y t ω ∈ B} ∂ν := by
    change ((ν.prod P).map (Function.uncurry Y)) B = _
    rw [Measure.map_apply hY hB]
    exact Measure.prod_apply (hY hB)
  have hCommon (B : Set ℝ) :
      (∫⁻ t, P {ω | Y t ω ∈ B} ∂ν) =
        ∫⁻ t, P {ω | reflectAtInf D.X 0 t ω ∈ B} ∂ν := by
    apply lintegral_congr
    intro t
    apply measure_congr
    filter_upwards [hYE] with ω hω
    change (Y t ω ∈ B) = (reflectAtInf D.X 0 t ω ∈ B)
    rw [hω t]
  have hLaw : V = expMeasure φ := by
    apply Measure.ext_of_Iic
    intro y
    rw [hV _ measurableSet_Iic, hCommon, ← ofReal_cdf, cdf_expMeasure_eq hφ]
    by_cases hy : 0 ≤ y
    · rw [if_pos hy]
      change (∫⁻ t, P {ω | reflectAtInf D.X 0 t ω ≤ y} ∂ν) = _
      simpa only [φ,neg_mul] using
        (sourceReflectedOriginCdfAtProbabilityClockV1 Ω P D ψ hψ q hq ν hν y hy)
    · rw [if_neg hy, ENNReal.ofReal_zero]
      have h0 (t : ℝ≥0) : P {ω | reflectAtInf D.X 0 t ω ∈ Iic y} = 0 := by
        rw [← measure_empty (μ := P)]
        apply measure_congr
        filter_upwards [originReflectNonnegative P D.X D.levy] with ω hω
        change (reflectAtInf D.X 0 t ω ≤ y) = False
        exact propext ⟨fun h => hy ((hω t).trans h), False.elim⟩
      simp only [h0, lintegral_zero]
  let c := ENNReal.ofReal q
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hExp : expMeasure φ = μ.withDensity (fun y => ENNReal.ofReal (φ * Real.exp (-φ*y))) := by
    change volume.withDensity (exponentialPDF φ) = _
    rw [← withDensity_indicator measurableSet_Ici]
    congr 1
    funext y
    by_cases hy : 0 ≤ y
    · rw [exponentialPDF_of_nonneg hy, indicator_of_mem (mem_Ici.mpr hy), neg_mul]
    · rw [exponentialPDF_of_neg (lt_of_not_ge hy), indicator_of_notMem (show y ∉ Ici 0 from hy)]
  have hDen : c⁻¹ • V =
      μ.withDensity (fun y => ENNReal.ofReal (φ/q * Real.exp (-φ*y))) := by
    rw [hLaw,hExp,← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hc0)]
    congr 1
    funext y
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hq]
    congr 1
    ring
  refine ⟨hq.le,fun B hB => ?_⟩
  change (μ.withDensity _) B = _
  rw [← hDen]
  change c⁻¹ * V B = _
  have hFm : Measurable (fun t => P {ω | Y t ω ∈ B}) := measurable_measure_prodMk_left (hY hB)
  rw [hV B hB,hν _ hFm]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT,one_mul]
  apply lintegral_congr
  intro t
  apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
  apply measure_congr
  filter_upwards [hYE] with ω hω
  change (Y t ω ∈ B) = (reflectAtInf D.X 0 t ω ∈ B)
  rw [hω t]
