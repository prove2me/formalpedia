-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.time_integrated_section_measures_tendsto_union
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T17:45:55.234144+00:00
-- url     : https://prove2.me/submissions/ef20aa6c-b333-434d-91b9-86a56253be3a

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.MonotoneConvergence
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem solution
    {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (M : Measure I) (P : Measure Ω) [SFinite P]
    (D : ℕ → Set (I × Ω)) (Dlim : Set (I × Ω))
    (hD : ∀ n, MeasurableSet (D n)) (hMono : Monotone D) (hUnion : (⋃ n, D n) = Dlim) :
    Tendsto
      (fun n => ∫⁻ t, P {w | (t,w) ∈ D n} ∂M) atTop
      (𝓝 (∫⁻ t, P {w | (t,w) ∈ Dlim} ∂M)) := by
  let f := fun (n : ℕ) (t : I) => P {w | (t,w) ∈ D n}
  have hfm (n : ℕ) : Measurable (f n) := measurable_measure_prodMk_left (hD n)
  have hfm' : Monotone f := fun n m h t => measure_mono fun w hw => hMono h hw
  have hsup (t : I) : (⨆ n : ℕ, f n t) = P {w | (t,w) ∈ Dlim} := by
    have hmono : Monotone (fun n : ℕ => {w : Ω | (t,w) ∈ D n}) :=
      fun n m h w hw => hMono h hw
    rw [← hmono.measure_iUnion (μ := P)]
    congr 1
    ext w
    have hw : (t,w) ∈ Dlim ↔ (t,w) ∈ ⋃ n, D n := by rw [hUnion]
    simpa only [mem_iUnion, mem_ofPred_eq] using hw.symm
  have hSupInt := lintegral_iSup (μ := M) hfm hfm'
  have htm : Monotone (fun n => ∫⁻ t, f n t ∂M) := fun n m h => lintegral_mono (hfm' h)
  have H := tendsto_atTop_iSup htm
  rw [← hSupInt] at H
  simpa only [hsup, f] using H
