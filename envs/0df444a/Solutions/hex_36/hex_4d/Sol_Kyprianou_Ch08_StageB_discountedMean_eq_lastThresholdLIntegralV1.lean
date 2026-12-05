-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedMean_eq_lastThresholdLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:19:06.015152+00:00
-- url     : https://prove2.me/submissions/c9fe7bc3-107a-44c7-986b-c3ff8357fc13

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_7e.hex_3d.Thm_Kyprianou_Ch08_StageB_discountedAt_eq_posTimeThresholdLIntegralV1
import Theorems.hex_d9.hex_bd.Thm_Kyprianou_Ch08_StageB_lastExitShifted_threshold_jointMeasurableV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ≥0) (q : ℝ) (hq : 0 < q)
    (hThresh : MeasurableSet {p : ℝ≥0 × Ω | τ p.2 ≤ (p.1 : WithTop ℝ≥0)}) :
    Integrable (fun w => discountedAt q (τ w)) P ∧
    ENNReal.ofReal ((∫ w, discountedAt q (τ w) ∂P) / q) =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t : ℝ))) *
        P {w | τ w ≤ (t : WithTop ℝ≥0)} ∂positiveTimeLebesgue := by
  let cal := positiveTimeLebesgue
  have : SFinite cal := by
    change SFinite ((volume.restrict (Ici (0 : ℝ))).map Real.toNNReal)
    infer_instance
  let J : ℝ≥0 × Ω → ℝ≥0∞ := fun p => if τ p.2 ≤ (p.1 : WithTop ℝ≥0) then
    ENNReal.ofReal (Real.exp (-q*(p.1 : ℝ))) else 0
  have hJ : Measurable J := Measurable.ite hThresh
    ((((measurable_const.mul measurable_coe_nnreal_real).exp).ennreal_ofReal).comp measurable_fst)
    measurable_const
  have hdf (w : Ω) : 0 ≤ discountedAt q (τ w) ∧ discountedAt q (τ w) ≤ 1 := by
    cases h : τ w with
    | top => simp [discountedAt]
    | coe t =>
      refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) t.coe_nonneg
  have hEq (w : Ω) : (∫⁻ t, J (t,w) ∂cal) = ENNReal.ofReal (discountedAt q (τ w) / q) :=
    (discountedAt_eq_posTimeThresholdLIntegralV1 q hq (τ w)).symm
  have hDm : Measurable (fun w => discountedAt q (τ w)) := by
    have heq : (fun w => discountedAt q (τ w)) =
        fun w => (∫⁻ t, J (t,w) ∂cal).toReal * q := by
      funext w
      rw [hEq, ENNReal.toReal_ofReal (div_nonneg (hdf w).1 hq.le), div_mul_cancel₀ _ hq.ne']
    rw [heq]
    exact ((hJ.lintegral_prod_left' (μ := cal)).ennreal_toReal).mul measurable_const
  have hDi : Integrable (fun w => discountedAt q (τ w)) P := by
    apply (integrable_const (1 : ℝ)).mono' hDm.aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hdf w).1]
      exact (hdf w).2
  refine ⟨hDi, ?_⟩
  rw [← MeasureTheory.integral_div, ofReal_integral_eq_lintegral_ofReal (hDi.div_const q)
    (Eventually.of_forall fun w => div_nonneg (hdf w).1 hq.le)]
  simp_rw [← hEq]
  rw [← lintegral_lintegral_swap (μ := cal) (ν := P) (f := fun t w => J (t,w)) hJ.aemeasurable]
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro t
  let B := {w | τ w ≤ (t : WithTop ℝ≥0)}
  have hB : MeasurableSet B := (measurable_const.prodMk measurable_id) hThresh
  have heq : (fun w => J (t,w)) = B.indicator (fun _ : Ω => ENNReal.ofReal (Real.exp (-q*(t : ℝ)))) := by
    funext w
    change (if τ w ≤ (t : WithTop ℝ≥0) then ENNReal.ofReal (Real.exp (-q*(t : ℝ))) else 0) = _
    split_ifs with h
    · exact (indicator_of_mem (show w ∈ B from h) (fun _ : Ω => ENNReal.ofReal (Real.exp (-q*(t : ℝ))))).symm
    · exact (indicator_of_notMem (show w ∉ B from h) (fun _ : Ω => ENNReal.ofReal (Real.exp (-q*(t : ℝ))))).symm
  change (∫⁻ w, J (t,w) ∂P) = _
  rw [heq]
  rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
