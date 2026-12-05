-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bounded_stopped_martingale_exponential_weight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:26:16.166808+00:00
-- url     : https://prove2.me/submissions/4bc420b0-03bf-4aa8-9fbf-935accfffc0e

import Theorems.hex_84.hex_e1.Thm_Kyprianou_Ch03_boundedStoppingDensityEventV1
import Theorems.hex_98.hex_32.Thm_Kyprianou_Ch08_StageB_bounded_stop_exponential_weight_fubini
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set MeasureTheory Filter Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hM : Martingale Z F P)
    (hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => Z u w) (Ici t) t)
    (n : ℝ≥0) (ρ : Ω → ℝ≥0)
    (hStop : IsStoppingTime F (fun w => (ρ w : WithTop ℝ≥0)))
    (hb : ∀ w, ρ w ≤ n) (k : ℝ) :
    (∫ w, Real.exp (k * (ρ w : ℝ)) * Z (ρ w) w ∂P) =
      (∫ w, Z n w ∂P) + ∫ s in (0 : ℝ)..(n : ℝ),
        k * Real.exp (k * s) * ∫ w in {w | s < (ρ w : ℝ)}, Z s.toNNReal w ∂P := by
  have hStopM : Measurable (fun w => (ρ w : WithTop ℝ≥0)) :=
    hStop.measurable.mono hStop.measurableSpace_le le_rfl
  have hm : Measurable (fun w => (ρ w : ℝ)) := by
    simpa only [WithTop.untopD_coe, Function.comp_def] using
      (measurable_coe_nnreal_real.comp ((WithTop.measurable_untopD 0).comp hStopM))
  obtain ⟨hi, hmean⟩ := Kyprianou.Ch03.boundedStoppingDensityEventV1 P F Z hM hRight
    ρ hStop n hb univ MeasurableSet.univ
  simp only [Set.indicator_univ] at hi hmean
  have hH (w : Ω) : (ρ w : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (hb w)⟩
  have hL (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (n : ℝ)) :
      (∫ w in {w | s < (ρ w : ℝ)}, Z (ρ w) w ∂P) =
        ∫ w in {w | s < (ρ w : ℝ)}, Z s.toNNReal w ∂P := by
    let E := {w : Ω | s < (ρ w : ℝ)}
    let t := s.toNNReal
    have htn : t ≤ n := by
      exact_mod_cast (show (t : ℝ) ≤ (n : ℝ) by simpa [t, Real.coe_toNNReal, hs.1.le] using hs.2)
    have ht : (t : ℝ) = s := Real.coe_toNNReal _ hs.1.le
    have hEt : MeasurableSet[F t] E := by
      convert hStop.measurableSet_gt t using 1
      ext w
      change s < (ρ w : ℝ) ↔ (t : WithTop ℝ≥0) < (ρ w : WithTop ℝ≥0)
      rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, ht]
    have hEstop : MeasurableSet[hStop.measurableSpace] E := by
      convert hStop.measurableSet_gt' t using 1
      ext w
      change s < (ρ w : ℝ) ↔ (t : WithTop ℝ≥0) < (ρ w : WithTop ℝ≥0)
      rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, ht]
    have hOpt := (Kyprianou.Ch03.boundedStoppingDensityEventV1 P F Z hM hRight
      ρ hStop n hb E hEstop).2
    have hEg : MeasurableSet E := F.le t _ hEt
    rw [integral_indicator hEg, integral_indicator hEg] at hOpt
    have hMk := integral_congr_ae (ae_restrict_of_ae (s := E) (hM.condExp_ae_eq htn))
    rw [setIntegral_condExp (F.le t) (hM.integrable n) hEt] at hMk
    exact hOpt.trans hMk
  rw [bounded_stop_exponential_weight_fubini P n k (NNReal.coe_nonneg n)
    (fun w => (ρ w : ℝ)) hm hH (fun w => Z (ρ w) w) hi
    (fun s w => Z s.toNNReal w) hL, hmean]
