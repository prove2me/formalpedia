-- Prove2me | solution 1 for PseudoEMetricSpace.boundedSpace_toPseudoMetricSpace
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:00:13.199178+00:00
-- url     : https://prove2.me/submissions/f5e9ba65-7422-45c8-8292-548b24e38877

import Mathlib

open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

set_option autoImplicit false

theorem solution {C : ℝ≥0}
    (hX : ∀ x y : X, edist x y ≤ C) :
    letI := PseudoEMetricSpace.toPseudoMetricSpace
      fun x y ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hX x y)
    BoundedSpace X := by
  letI : PseudoMetricSpace X := PseudoEMetricSpace.toPseudoMetricSpace fun x y => ne_top_of_le_ne_top ENNReal.coe_ne_top (hX x y)
  exact Metric.boundedSpace_iff.mpr ⟨C, fun x y => ENNReal.toReal_mono ENNReal.coe_ne_top (hX x y)⟩

