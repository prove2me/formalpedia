-- Prove2me | solution 1 for IsCadlag.norm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:48:37.3338+00:00
-- url     : https://prove2.me/submissions/917e696b-adbc-42e7-aa74-b73695898bf3

import Definitions.hex_ab.hex_87.Def_SourceProof_d0ff1b6f7ffd068f94bdfb97
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]

section Jump

end Jump

theorem solution {κ F : Type*} [TopologicalSpace κ] [NormedAddCommGroup F] [Preorder κ]
    {f : κ → F} (hf : IsCadlag f) : IsCadlag (fun i ↦ ‖f i‖) := by
  first
  | exact Prove2MeSourceProof.h_d0ff1b6f7ffd068f94bdfb97
  | apply Prove2MeSourceProof.h_d0ff1b6f7ffd068f94bdfb97 <;> assumption
