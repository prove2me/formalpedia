-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reverse_lamperti_recovers_finite_population_at_occupation_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:15:11.709947+00:00
-- url     : https://prove2.me/submissions/e5bad9f0-36a5-428f-9c15-14ce3144a746

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e2.hex_b3.Thm_Kyprianou_Ch10_Bridges_finite_positive_integrated_clock_inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (ω : Ω)
    (r b : Time) (hr : r < b)
    (hPath : Measurable (fun s : ℝ => Y.process s.toNNReal ω))
    (hFinite : Clock.occupation Y.process ω b ≠ ⊤)
    (hPos : ∀ s ∈ Ioc (r : ℝ) (b : ℝ), 0 < Y.process s.toNNReal ω)
    (hm : Y.process r ω ≠ ⊤) :
    lampertiReverse Y ω (Clock.occupation Y.process ω r).toNNReal = some (Y.process r ω).toReal := by
  let A := Clock.occupation Y.process ω
  have hM : Monotone A := fun _ _ h => lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast h))
  have hFr : A r ≠ ⊤ := ne_top_of_le_ne_top hFinite (hM hr.le)
  have hI : Clock.inverse A (A r) = (r : Mass) :=
    Kyprianou.Ch10.Bridges.finite_positive_integrated_clock_inverse (fun s => Y.process s.toNNReal ω) hPath r b hr hFinite hPos
  change lampertiReverse Y ω (A r).toNNReal = _
  unfold lampertiReverse
  change (if Clock.inverse A ((A r).toNNReal : Mass) = ⊤ then none else _) = _
  rw [ENNReal.coe_toNNReal hFr, hI]
  simp [hm]

