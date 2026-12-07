-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.strict_lifetime_truncated_infimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:44:54.165893+00:00
-- url     : https://prove2.me/submissions/5f90d781-c889-4f26-96d6-f8f01bb548bd

import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (S : Set ℝ≥0∞) (l : ℝ≥0∞) :
    sInf (S ∩ Iio l) = if sInf S < l then sInf S else ⊤ := by
  by_cases h : sInf S < l
  · rw [if_pos h]
    apply le_antisymm
    · by_contra! hBad
      obtain ⟨s,hs,hslt⟩ := sInf_lt_iff.mp
        (show sInf S < min l (sInf (S ∩ Iio l)) from lt_min h hBad)
      exact (lt_min_iff.mp hslt).2.not_ge
        (sInf_le (show s ∈ S ∩ Iio l from ⟨hs,(lt_min_iff.mp hslt).1⟩))
    · exact sInf_le_sInf inter_subset_left
  · rw [if_neg h]
    have hEmpty : S ∩ Iio l = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact h (lt_of_le_of_lt (sInf_le hs.1) hs.2)
    simp [hEmpty]

