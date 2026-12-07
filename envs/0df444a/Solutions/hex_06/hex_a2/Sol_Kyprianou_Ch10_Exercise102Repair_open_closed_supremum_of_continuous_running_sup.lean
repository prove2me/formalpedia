-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.open_closed_supremum_of_continuous_running_sup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:47:39.400222+00:00
-- url     : https://prove2.me/submissions/a4f7a6a4-6b26-42e5-8cc9-0124be407a1a

import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ≥0∞)
    (t : ℝ≥0) (ht : 0 < t)
    (hC : ContinuousAt (fun r : ℝ≥0 => sSup (f '' Iic r)) t) :
    sSup (f '' Iio t) = sSup (f '' Iic t) := by
  apply le_antisymm (sSup_le_sSup (Set.image_mono Iio_subset_Iic_self))
  haveI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  apply le_of_tendsto (hC.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact sSup_le_sSup (Set.image_mono (Iic_subset_Iio.mpr hr))

