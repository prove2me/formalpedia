-- Prove2me | Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
-- name    : BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:56:24.725331+00:00
-- url     : https://prove2.me/theorems/4c6a8fba-4070-4e6d-8b88-fcedcbcb1c7a
-- title:
--   BrownianMotion definitions: Dense Countable
-- statement:
--   This module preserves the definitions and supporting declarations in the Dense Countable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/DenseCountable.lean#L17-L20

import Mathlib.Topology.Bases

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# A dense countable subset of a second-countable topological space

-/

@[expose] public section

/-- A countable dense subset of a second-countable topological space. -/
noncomputable def denseCountable (T : Type*) [TopologicalSpace T] [SecondCountableTopology T] :
    Set T :=
  (TopologicalSpace.exists_countable_dense T).choose


