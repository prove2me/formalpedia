-- Prove2me | solution 1 for countable_denseCountable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:55:37.478161+00:00
-- url     : https://prove2.me/submissions/6817efdc-77f8-440c-94d8-ed84110f7538

import Definitions.hex_0c.hex_a9.Def_SourceProof_e6a3bf91c9711dfd6a7c7858
import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# A dense countable subset of a second-countable topological space

-/

theorem solution {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    (denseCountable T).Countable := by
  first
  | exact Prove2MeSourceProof.h_e6a3bf91c9711dfd6a7c7858
  | apply Prove2MeSourceProof.h_e6a3bf91c9711dfd6a7c7858 <;> assumption
