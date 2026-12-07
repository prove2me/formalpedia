-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.clamped_positive_time_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:20:33.842174+00:00
-- url     : https://prove2.me/submissions/cc0fa367-c432-40fb-bc69-d50bf53a940d

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Lattice

open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ)
    (h : ∀ t, ContinuousWithinAt f (Ici t) t) (b : ℝ≥0∞) (t : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => f (min (s : ℝ≥0∞) b).toNNReal) (Ici t) t := by
  by_cases hb : b = ⊤
  · simpa [hb] using h t
  let c := b.toNNReal
  have he (s : ℝ≥0) : (min (s : ℝ≥0∞) b).toNNReal = min s c := by
    have H : ((c : ℝ≥0) : ℝ≥0∞) = b := ENNReal.coe_toNNReal hb
    nth_rw 1 [← H]
    -- Only the upper cap is to be rewritten before converting the minimum.
    change (min (s : ℝ≥0∞) ((c : ℝ≥0) : ℝ≥0∞)).toNNReal = _
    rw [← ENNReal.coe_min, ENNReal.toNNReal_coe]
  simp only [he]
  let g : ℝ≥0 → ℝ≥0 := fun s => min s c
  have hg : Continuous g := continuous_id.min continuous_const
  have hm : MapsTo g (Ici t) (Ici (g t)) := fun s hs => min_le_min_right c hs
  change ContinuousWithinAt (f ∘ g) (Ici t) t
  exact (h (g t)).comp (hg.continuousWithinAt (s := Ici t) (x := t)) hm
