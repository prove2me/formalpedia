-- Prove2me | Definitions.hex_12.hex_47.Def_SourceProof_af4d4459ff20828cb4b807a3
-- name    : SourceProof_af4d4459ff20828cb4b807a3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:44:19.438603+00:00
-- url     : https://prove2.me/theorems/12476423-17d1-4ead-833d-bc22d48fafa1
-- title:
--   Source proof: norm sq
-- statement:
--   This module preserves the source proof of norm sq in the Cadlag development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L133-L135

import Definitions.hex_ab.hex_87.Def_SourceProof_d0ff1b6f7ffd068f94bdfb97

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
theorem _root_.Prove2MeSourceProof.h_af4d4459ff20828cb4b807a3 {κ F : Type*} [TopologicalSpace κ] [NormedAddCommGroup F] [Preorder κ]
    {f : κ → F} (hf : IsCadlag f) : IsCadlag (fun i ↦ ‖f i‖ ^ 2) :=
  (_root_.Prove2MeSourceProof.h_d0ff1b6f7ffd068f94bdfb97 (hf := hf)).continuous_comp (continuous_pow 2)
end IsCadlag


