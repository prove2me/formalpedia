-- Prove2me | solution 1 for Kyprianou.Ch04.finiteTailBandDataV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:55:08.52219+00:00
-- url     : https://prove2.me/submissions/9eefae7a-3f13-4742-b591-5e65b72ab3a5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Positive finite cutoffs give integrable marks, square integrable marks and the quadratic tail budget. -/
theorem solution (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    let B : Set ℝ := {x | a < |x| ∧ |x| ≤ b}
    MeasurableSet B ∧ ν B < ⊤ ∧ Integrable (fun x : ℝ => x) (ν.restrict B) ∧
      MemLp (fun x : ℝ => x) 2 (ν.restrict B) ∧
      (∫ x in B, x^2 ∂ν) ≤
        (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal := by
  intro B
  let C : Set ℝ := {z | |z| ≤ b}
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_id.abs).inter
    (measurableSet_le measurable_id.abs measurable_const)
  have hf : ν B < ⊤ := (measure_mono (show B ⊆ {z | a ≤ |z|} from
    fun z hz => hz.1.le)).trans_lt (hν.measure_setOf_abs_ge_lt_top ha)
  letI : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr hf.ne
  have hi : Integrable (fun x : ℝ => x) (ν.restrict B) :=
    Integrable.mono' (integrable_const (1:ℝ)) measurable_id.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hB] with z hz
          rw [Real.norm_eq_abs]; exact hz.2.trans hb.le)
  have h2 : MemLp (fun x : ℝ => x) 2 (ν.restrict B) := by
    apply MemLp.of_bound measurable_id.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem hB] with z hz
    rw [Real.norm_eq_abs]
    exact hz.2.trans hb.le
  have hC : MeasurableSet C := measurableSet_le measurable_id.abs measurable_const
  have hCfin : (∫⁻ z in C, ENNReal.ofReal (z^2) ∂ν) < ⊤ := by
    have he : (∫⁻ z in C, ENNReal.ofReal (z^2) ∂ν) =
        ∫⁻ z in C, ENNReal.ofReal (min 1 (z^2)) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hC] with z hz
      rw [min_eq_right]
      have hz' : |z| < 1 := hz.trans_lt hb
      nlinarith [sq_abs z, abs_nonneg z]
    rw [he]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hν.2
  have hnn : 0 ≤ ∫ x in B, x^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have he := ofReal_integral_eq_lintegral_ofReal h2.integrable_sq
    (Eventually.of_forall fun z => sq_nonneg z)
  have hle : (∫⁻ z in B, ENNReal.ofReal (z^2) ∂ν) ≤
      ∫⁻ z in C, ENNReal.ofReal (z^2) ∂ν :=
    lintegral_mono' (Measure.restrict_mono (fun z hz => hz.2) le_rfl) le_rfl
  rw [← he] at hle
  have henergy : (∫ x in B, x^2 ∂ν) ≤
      (∫⁻ z in C, ENNReal.ofReal (z^2) ∂ν).toReal := by
    simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hCfin.ne hle
  exact ⟨hB,hf,hi,h2,henergy⟩
