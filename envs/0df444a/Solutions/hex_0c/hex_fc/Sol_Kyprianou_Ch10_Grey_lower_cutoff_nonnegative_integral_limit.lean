-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.lower_cutoff_nonnegative_integral_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:19:55.666976+00:00
-- url     : https://prove2.me/submissions/67bd3d72-78d8-466f-93ef-a9bf616ab0a9

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem solution {ι : Type} [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)]
    (R : ℝ → ℝ≥0∞) (a : ℝ) (v : ι → ℝ)
    (hv : ∀ t, 0 ≤ v t) (hm : Antitone v) (hlim : Tendsto v atTop (nhds 0))
    [NeBot (atTop : Filter ι)] :
    Tendsto
      (fun t => ∫⁻ s in Ioc (v t) a, R s ∂volume)
      atTop (nhds (∫⁻ s in Ioc (0 : ℝ) a, R s ∂volume)) := by
  let μ := (volume : Measure ℝ).withDensity R
  let S := fun t => Ioc (v t) a
  have hMono : Monotone S := fun _ _ h => Ioc_subset_Ioc_left (hm h)
  have hCover : (⋃ i, S i) = Ioc (0 : ℝ) a := by
    ext s
    constructor
    · intro hs
      obtain ⟨i,hi⟩ := mem_iUnion.mp hs
      exact ⟨(hv i).trans_lt hi.1,hi.2⟩
    · intro hs
      obtain ⟨i,hi⟩ := (hlim.eventually (Iio_mem_nhds hs.1)).exists
      exact mem_iUnion.mpr ⟨i,⟨hi,hs.2⟩⟩
  have H := tendsto_measure_iUnion_atTop (μ := μ) hMono
  rw [hCover,withDensity_apply _ measurableSet_Ioc] at H
  refine H.congr' (Eventually.of_forall fun i => ?_)
  exact withDensity_apply _ measurableSet_Ioc
