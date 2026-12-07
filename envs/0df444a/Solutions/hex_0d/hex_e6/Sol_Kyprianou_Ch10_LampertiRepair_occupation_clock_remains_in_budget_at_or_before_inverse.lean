-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:18:03.576629+00:00
-- url     : https://prove2.me/submissions/efc1a090-6db9-47d8-86b4-1b9e6611a7ba

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_d7.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_occupation_strict_level_detected_at_earlier_physical_time

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (K : Mass) (t : Time)
    (ht : (t : Mass) ≤ Clock.inverse (Clock.occupation Y w) K) :
    Clock.occupation Y w t ≤ K := by
  by_contra! h
  obtain ⟨s,hs,hK⟩ := Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time Y w K t h
  have H : Clock.inverse (Clock.occupation Y w) K ≤ (s : Mass) := by
    apply sInf_le
    exact ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using hK⟩
  exact (ENNReal.coe_lt_coe.mpr hs).not_ge (ht.trans H)
