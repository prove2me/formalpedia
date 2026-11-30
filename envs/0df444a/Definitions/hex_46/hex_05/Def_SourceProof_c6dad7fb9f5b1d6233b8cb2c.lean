-- Prove2me | Definitions.hex_46.hex_05.Def_SourceProof_c6dad7fb9f5b1d6233b8cb2c
-- name    : SourceProof_c6dad7fb9f5b1d6233b8cb2c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:20.376873+00:00
-- url     : https://prove2.me/theorems/4605cbae-ccd4-4890-af42-ad50d76ea041
-- title:
--   Source proof: mono right
-- statement:
--   This module preserves the source proof of mono right in the Topology development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L86-L95

import Definitions.hex_fb.hex_c4.Def_SourceProof_71e65fdd79cc1aea8d254431
import Definitions.hex_40.hex_6d.Def_SourceProof_ff8ed6d19ea58decc48b4f50
import Mathlib.Topology.MetricSpace.HolderNorm


@[expose] public section

open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

namespace HolderOnWith
theorem _root_.Prove2MeSourceProof.h_c6dad7fb9f5b1d6233b8cb2c {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {C r s : ℝ≥0} {t : Set X} (hf : HolderOnWith C r f t) (hs : s ≤ r)
    {C' : ℝ≥0} (ht : ∀ ⦃x⦄, x ∈ t → ∀ ⦃y⦄, y ∈ t → edist x y ≤ C') :
    ∃ C', HolderOnWith C' s f t := by
  simp_rw [← HolderWith.restrict_iff] at *
  let := PseudoEMetricSpace.toPseudoMetricSpace
    fun x y : t ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (ht x.2 y.2)
  have : BoundedSpace t :=
    _root_.Prove2MeSourceProof.h_71e65fdd79cc1aea8d254431 fun x y : t ↦ ht x.2 y.2
  exact _root_.Prove2MeSourceProof.h_ff8ed6d19ea58decc48b4f50 ⟨C, hf⟩ hs
end HolderOnWith


