-- Prove2me | solution 2 for MeasureTheory.StronglyAdapted.indexComap
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:48:01.674189+00:00
-- url     : https://prove2.me/submissions/7e31b76f-f884-4418-8e50-551182ca4222

import Definitions.hex_9a.hex_eb.Def_SourceProof_60ea8ab7fa051a5f3eb8a4eb

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52

/-
Copyright (c) 2025 Thomas Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Zhu
-/


open MeasureTheory



variable {ι ι' Ω : Type*} [Preorder ι] [Preorder ι'] {mΩ : MeasurableSpace Ω}

variable {𝓕 : Filtration ι mΩ} {f : ι' → ι} (hf : Monotone f)

variable {E : Type*} [TopologicalSpace E] {X : ι → Ω → E}

theorem solution (hX : StronglyAdapted 𝓕 X) (hf : Monotone f) :
    StronglyAdapted (𝓕.indexComap hf) (X ∘ f) := by
  first
  | exact Prove2MeSourceProof.h_60ea8ab7fa051a5f3eb8a4eb
  | apply Prove2MeSourceProof.h_60ea8ab7fa051a5f3eb8a4eb <;> assumption

