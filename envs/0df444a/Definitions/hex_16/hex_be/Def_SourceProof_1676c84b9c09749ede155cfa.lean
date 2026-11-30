-- Prove2me | Definitions.hex_16.hex_be.Def_SourceProof_1676c84b9c09749ede155cfa
-- name    : SourceProof_1676c84b9c09749ede155cfa
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:20.343801+00:00
-- url     : https://prove2.me/theorems/16beec6c-c671-5c26-b53e-95bff45b5e39
-- title:
--   Pairwise disjoint closed balls around separated points
-- statement:
--   Pairwise disjoint closed balls around separated points. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Metric.lean#L23-L32

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.MetricSeparated


@[expose] public section

open ENNReal NNReal

namespace Metric
namespace IsSeparated

theorem _root_.Prove2MeSourceProof.h_1676c84b9c09749ede155cfa {E : Type*} [PseudoEMetricSpace E]
    {s : Set E} {ε : ℝ≥0∞} (hs : IsSeparated ε s) :
    s.PairwiseDisjoint (Metric.closedEBall · (ε / 2)) := by
  refine fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ (hs hx hy hxy).not_ge ?_
  calc edist x y
  _ ≤ edist x z + edist y z := edist_triangle_right x y z
  _ ≤ ε / 2 + ε / 2 := by grw [Metric.mem_closedEBall'.1 hzx, Metric.mem_closedEBall'.1 hzy]
  _ = ε := ENNReal.add_halves ε
end IsSeparated
end Metric


