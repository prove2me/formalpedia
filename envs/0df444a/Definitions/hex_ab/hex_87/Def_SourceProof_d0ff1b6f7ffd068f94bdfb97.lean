-- Prove2me | Definitions.hex_ab.hex_87.Def_SourceProof_d0ff1b6f7ffd068f94bdfb97
-- name    : SourceProof_d0ff1b6f7ffd068f94bdfb97
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:22.26293+00:00
-- url     : https://prove2.me/theorems/ab879791-e71f-4cac-87e3-0289de64cb26
-- title:
--   Source proof: norm
-- statement:
--   This module preserves the source proof of norm in the Cadlag development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L129-L131

import Definitions.hex_17.hex_66.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F001
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/

@[expose] public section

open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]

section Jump

end Jump

namespace IsCadlag
theorem _root_.Prove2MeSourceProof.h_d0ff1b6f7ffd068f94bdfb97 {κ F : Type*} [TopologicalSpace κ] [NormedAddCommGroup F] [Preorder κ]
    {f : κ → F} (hf : IsCadlag f) : IsCadlag (fun i ↦ ‖f i‖) :=
  hf.continuous_comp continuous_norm
end IsCadlag


