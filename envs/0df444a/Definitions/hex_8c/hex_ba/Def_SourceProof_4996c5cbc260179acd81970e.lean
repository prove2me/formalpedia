-- Prove2me | Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e
-- name    : SourceProof_4996c5cbc260179acd81970e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:11:21.653667+00:00
-- url     : https://prove2.me/theorems/8cbaca69-e269-464f-beb9-12556fd4ed3a
-- title:
--   Source proof: dense dense Countable
-- statement:
--   This module preserves the source proof of dense dense Countable in the Dense Countable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/DenseCountable.lean#L22-L24

import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# A dense countable subset of a second-countable topological space

-/

@[expose] public section

theorem _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    Dense (denseCountable T) :=
  (TopologicalSpace.exists_countable_dense T).choose_spec.2


