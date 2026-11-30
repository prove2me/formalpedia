-- Prove2me | Definitions.hex_0c.hex_a9.Def_SourceProof_e6a3bf91c9711dfd6a7c7858
-- name    : SourceProof_e6a3bf91c9711dfd6a7c7858
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:18:54.786018+00:00
-- url     : https://prove2.me/theorems/0ca9cf71-7421-4280-8588-547306032260
-- title:
--   Source proof: countable dense Countable
-- statement:
--   This module preserves the source proof of countable dense Countable in the Dense Countable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/DenseCountable.lean#L26-L28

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

theorem _root_.Prove2MeSourceProof.h_e6a3bf91c9711dfd6a7c7858 {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    (denseCountable T).Countable :=
  (TopologicalSpace.exists_countable_dense T).choose_spec.1


