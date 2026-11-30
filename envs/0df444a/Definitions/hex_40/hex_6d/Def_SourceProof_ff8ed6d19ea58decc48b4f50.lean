-- Prove2me | Definitions.hex_40.hex_6d.Def_SourceProof_ff8ed6d19ea58decc48b4f50
-- name    : SourceProof_ff8ed6d19ea58decc48b4f50
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:16.627377+00:00
-- url     : https://prove2.me/theorems/406df918-38c0-48aa-bf55-81df456c350c
-- title:
--   BrownianMotion source proof in Topology
-- statement:
--   BrownianMotion source proof in Topology. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L53-L68

import Mathlib.Topology.MetricSpace.HolderNorm


@[expose] public section

open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

namespace MemHolder
theorem _root_.Prove2MeSourceProof.h_ff8ed6d19ea58decc48b4f50 {X Y : Type*} [PseudoMetricSpace X] [hX : BoundedSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {r s : ℝ≥0} (hf : MemHolder r f) (hs : s ≤ r) :
    MemHolder s f := by
  obtain ⟨C, hf⟩ := hf
  obtain rfl | hr := eq_zero_or_pos r
  · rw [nonpos_iff_eq_zero.1 hs]
    exact ⟨C, hf⟩
  obtain ⟨C', hC'⟩ := Metric.boundedSpace_iff_nndist.1 hX
  refine ⟨C * C' ^ (r - s : ℝ), fun x y ↦ ?_⟩
  obtain h | h := eq_or_ne (edist x y) 0
  · have := hf x y
    simp_all
  nth_grw 1 [hf x y, ← sub_add_cancel r.toReal s, ENNReal.rpow_add _ _ h (edist_ne_top _ _),
    edist_nndist, edist_nndist, edist_nndist, hC', ENNReal.coe_mul, mul_assoc,
    ENNReal.coe_rpow_of_nonneg]
  all_goals simpa
end MemHolder


