-- Prove2me | solution 1 for Mata2024.Bridges.exponentialClockAvoidsRandomTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:51.317361+00:00
-- url     : https://prove2.me/submissions/8ff0aae9-01fa-41aa-abbe-212ba7820e45

import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (q : ℝ) (hq : 0<q) (T : Ω→ℝ≥0∞) (hmT : Measurable T) :
    ∀ᵐ z : Ω×ℝ ∂P.prod (expMeasure q), (z.2.toNNReal:ℝ≥0∞)≠T z.1 := by
  let μ := expMeasure q
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hq
  have hm : MeasurableSet {z : Ω×ℝ | (z.2.toNNReal:ℝ≥0∞)≠T z.1} :=
    (measurableSet_eq_fun
      (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      (hmT.comp measurable_fst)).compl
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply ae_of_all
  intro ω
  have hPos := (Mata2024.Bridges.exponentialRealSurvival q hq).2
  have hn : μ {((T ω).toNNReal:ℝ)}=0 :=
    (withDensity_absolutelyContinuous _ _) (by simp : (volume : Measure ℝ) {((T ω).toNNReal:ℝ)}=0)
  have he : ∀ᵐ t : ℝ ∂μ,t≠((T ω).toNNReal:ℝ) := measure_eq_zero_iff_ae_notMem.mp hn
  filter_upwards [hPos,he] with t hp hh
  intro heq
  have H := congrArg ENNReal.toNNReal heq
  rw [ENNReal.toNNReal_coe] at H
  exact hh (by simpa only [Real.coe_toNNReal _ hp.le] using congrArg (fun u : ℝ≥0 => (u:ℝ)) H)
