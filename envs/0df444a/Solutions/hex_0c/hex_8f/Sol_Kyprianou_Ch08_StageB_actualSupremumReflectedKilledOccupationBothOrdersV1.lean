-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualSupremumReflectedKilledOccupationBothOrdersV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:01:39.465416+00:00
-- url     : https://prove2.me/submissions/ca32ff20-7739-4618-86f5-b1f0950807ea

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5c.hex_9a.Thm_Kyprianou_Ch08_StageB_jointlyMeasurableWeightedKilledOccupationV1
import Theorems.hex_33.hex_0a.Thm_Kyprianou_Ch08_StageB_sourceSupremumReflectionAndExitMeasurableVersionsV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Pointwise Classical
set_option autoImplicit false

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x a : ℝ)
    (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a) :
    ∃ U : Measure ℝ, IsSupremumReflectedPotential P D.X q x a U ∧ U (Icc 0 a)ᶜ = 0 ∧
      ∀ A : Set ℝ, MeasurableSet A →
        U A = ∫⁻ w, ∫⁻ t : ℝ≥0, if (t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧
          reflectAtSup D.X x t w ∈ A then ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
          else 0 ∂positiveTimeLebesgue ∂P := by
  classical
  obtain ⟨Y,τ,hY,hτ,hAE⟩ :=
    sourceSupremumReflectionAndExitMeasurableVersionsV1 P D x a hx ha
  let W : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul NNReal.continuous_coe.measurable))
  haveI : SFinite positiveTimeLebesgue := inferInstanceAs
    (SFinite (((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal))
  obtain ⟨U,hU⟩ := jointlyMeasurableWeightedKilledOccupationV1
    P positiveTimeLebesgue τ hτ Y hY W hW
  have hO : IsSupremumReflectedPotential P D.X q x a U := by
    refine ⟨hq,hx,hxa.le,ha,fun A hA => ?_⟩
    rw [(hU A hA).1]
    apply lintegral_congr
    intro t
    apply congrArg (fun z : ℝ≥0∞ => W t * z)
    apply measure_congr
    filter_upwards [hAE] with w hw
    change ((t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ A) =
      ((t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧ reflectAtSup D.X x t w ∈ A)
    rw [hw.1 t,hw.2]
  have hSupport : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < reflectedSupExit D.X x a w →
      reflectAtSup D.X x t w ∈ Icc 0 a := by
    filter_upwards [D.levy.cadlag_ae] with w hw
    intro t ht
    have hl : 0 ≤ reflectAtSup D.X x t w := by
      have hB := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => D.X s w) hw t
      have hsmall : D.X t w ≤ runningSup D.X t w := le_csSup hB ⟨t,le_rfl,rfl⟩
      exact sub_nonneg.mpr (hsmall.trans (le_max_right _ _))
    refine ⟨hl,?_⟩
    by_cases hz : t = 0
    · subst t
      have h0 : D.X 0 w = 0 := congrFun D.levy.start_zero w
      have hS : {z : ℝ | ∃ s : ℝ≥0, s ≤ 0 ∧ z = D.X s w} = {0} := by
        ext z
        simp only [le_zero_iff, exists_eq_left, h0, mem_ofPred_eq, mem_singleton_iff]
      simpa only [reflectAtSup,runningSup,hS,csSup_singleton,max_eq_left hx,h0,sub_zero] using hxa.le
    · by_contra! hgt
      exact (not_le_of_gt ht) (show reflectedSupExit D.X x a w ≤ (t : WithTop ℝ≥0) from
        sInf_le ⟨t,pos_iff_ne_zero.mpr hz,rfl,hgt⟩)
  refine ⟨U,hO,?_,?_⟩
  · rw [hO.2.2.2.2 _ measurableSet_Icc.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards with t
    have hNull : P {w | (t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧
        reflectAtSup D.X x t w ∈ (Icc 0 a)ᶜ} = 0 := by
      have ho : ∀ᵐ w ∂P, ¬ ((t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧
          reflectAtSup D.X x t w ∈ (Icc 0 a)ᶜ) := by
        filter_upwards [hSupport] with w hw
        exact fun h => h.2 (hw t h.1)
      simpa only [not_not] using (ae_iff.mp ho)
    rw [hNull,mul_zero]
    rfl
  · intro A hA
    rw [(hU A hA).2]
    apply lintegral_congr_ae
    filter_upwards [hAE] with w hw
    apply lintegral_congr
    intro t
    simp only [hw.1 t,hw.2,W]
