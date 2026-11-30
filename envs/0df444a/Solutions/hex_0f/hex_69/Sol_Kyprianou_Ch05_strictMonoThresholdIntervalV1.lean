-- Prove2me | solution 1 for Kyprianou.Ch05.strictMonoThresholdIntervalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:37:20.42981+00:00
-- url     : https://prove2.me/submissions/91fb3c34-1366-461f-9524-ef3f4d21c7af

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Threshold sets of a continuous strictly increasing function on a half-open interval. -/
theorem solution (g : Real → Real) (a b t : Real) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hm : StrictMonoOn g (Icc a b)) :
    ∃ r ∈ Icc a b, {z : Real | t < g z} ∩ Ioc a b = Ioc r b := by
  by_cases ht : t < g a
  · refine ⟨a,⟨le_rfl,hab.le⟩,?_⟩
    ext z
    constructor
    · exact fun h => h.2
    · intro hz
      exact ⟨ht.trans (hm ⟨le_rfl,hab.le⟩ ⟨hz.1.le,hz.2⟩ hz.1),hz⟩
  by_cases hb : g b ≤ t
  · refine ⟨b,⟨hab.le,le_rfl⟩,?_⟩
    rw [Ioc_self]
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzb := hm.monotoneOn ⟨hz.2.1.le,hz.2.2⟩ ⟨hab.le,le_rfl⟩ hz.2.2
    exact (not_lt_of_ge (hzb.trans hb)) hz.1
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hab.le hg
    (show t ∈ Icc (g a) (g b) from ⟨le_of_not_gt ht,(lt_of_not_ge hb).le⟩)
  refine ⟨r,hr,?_⟩
  ext z
  constructor
  · intro hz
    refine ⟨?_ ,hz.2.2⟩
    by_contra! h
    have hzr := hm.monotoneOn ⟨hz.2.1.le,hz.2.2⟩ hr h
    exact (not_lt_of_ge (he ▸ hzr)) hz.1
  · intro hz
    have hza : a < z := hr.1.trans_lt hz.1
    exact ⟨he ▸ hm hr ⟨hza.le,hz.2⟩ hz.1,⟨hza,hz.2⟩⟩
