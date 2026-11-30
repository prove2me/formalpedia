-- Prove2me | Definitions.hex_bf.hex_ef.Def_SourceProof_007295443398266e4b8a54b3
-- name    : SourceProof_007295443398266e4b8a54b3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:32:43.977514+00:00
-- url     : https://prove2.me/theorems/bfefca8f-3ee6-5d22-a99d-b9ef092744e9
-- title:
--   Source proof: mono
-- statement:
--   This module preserves the source proof of mono in the Topology development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L70-L77

import Definitions.hex_fb.hex_c4.Def_SourceProof_71e65fdd79cc1aea8d254431
import Definitions.hex_40.hex_6d.Def_SourceProof_ff8ed6d19ea58decc48b4f50


@[expose] public section

open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

namespace MemHolder
theorem _root_.Prove2MeSourceProof.h_007295443398266e4b8a54b3 {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {r s : ℝ≥0} (hf : MemHolder r f) (hs : s ≤ r) {C' : ℝ≥0}
    (hX : ∀ x y : X, edist x y ≤ C') :
    MemHolder s f := by
  let := PseudoEMetricSpace.toPseudoMetricSpace
    fun x y ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hX x y)
  have := _root_.Prove2MeSourceProof.h_71e65fdd79cc1aea8d254431 hX
  exact (_root_.Prove2MeSourceProof.h_ff8ed6d19ea58decc48b4f50 (hf := hf)) hs
end MemHolder


