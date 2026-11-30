-- Prove2me | Definitions.hex_fb.hex_c4.Def_SourceProof_71e65fdd79cc1aea8d254431
-- name    : SourceProof_71e65fdd79cc1aea8d254431
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:06:47.714176+00:00
-- url     : https://prove2.me/theorems/fbc4a465-1264-4397-aee6-048288d22cac
-- title:
--   Bounded extended metric space and metric structure
-- statement:
--   Bounded extended metric space and metric structure. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L41-L51

import Mathlib.Topology.MetricSpace.HolderNorm


@[expose] public section

open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

namespace PseudoEMetricSpace
theorem _root_.Prove2MeSourceProof.h_71e65fdd79cc1aea8d254431 {C : ℝ≥0}
    (hX : ∀ x y : X, edist x y ≤ C) :
    letI := PseudoEMetricSpace.toPseudoMetricSpace
      fun x y ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hX x y)
    BoundedSpace X := by
  let := PseudoEMetricSpace.toPseudoMetricSpace
    fun x y ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hX x y)
  rw [Metric.boundedSpace_iff]
  refine ⟨C, fun x y ↦ ?_⟩
  grw [dist_edist, hX, ENNReal.coe_toReal]
  exact ENNReal.coe_ne_top
end PseudoEMetricSpace


