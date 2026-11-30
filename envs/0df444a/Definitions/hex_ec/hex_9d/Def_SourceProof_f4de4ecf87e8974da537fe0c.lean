-- Prove2me | Definitions.hex_ec.hex_9d.Def_SourceProof_f4de4ecf87e8974da537fe0c
-- name    : SourceProof_f4de4ecf87e8974da537fe0c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:11.336455+00:00
-- url     : https://prove2.me/theorems/ec9d96b6-356a-4d82-9269-f550d7089be0
-- title:
--   BrownianMotion source proof in Topology
-- statement:
--   BrownianMotion source proof in Topology. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L19-L20

import Mathlib.Topology.MetricSpace.HolderNorm


@[expose] public section

open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem _root_.Prove2MeSourceProof.h_f4de4ecf87e8974da537fe0c (hs : Dense s) (x : X) : ((𝓝 x).comap ((↑) : s → X)).NeBot :=
  hs.isDenseInducing_val.comap_nhds_neBot _


