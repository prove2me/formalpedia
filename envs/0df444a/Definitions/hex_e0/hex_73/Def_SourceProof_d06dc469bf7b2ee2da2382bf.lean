-- Prove2me | Definitions.hex_e0.hex_73.Def_SourceProof_d06dc469bf7b2ee2da2382bf
-- name    : SourceProof_d06dc469bf7b2ee2da2382bf
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:06.991938+00:00
-- url     : https://prove2.me/theorems/e073c525-8342-42a5-8a2c-2030a5e30d82
-- title:
--   BrownianMotion source proof in Metric
-- statement:
--   BrownianMotion source proof in Metric. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Metric.lean#L34-L36

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.MetricSeparated


@[expose] public section

open ENNReal NNReal

namespace Metric
@[simp]
theorem _root_.Prove2MeSourceProof.h_d06dc469bf7b2ee2da2382bf {E : Type*} [PseudoEMetricSpace E] {x : E} {r : ℝ≥0∞} :
    (closedEBall x r).Nonempty := ⟨x, mem_closedEBall_self⟩
end Metric


