-- Prove2me | solution 1 for MeasureTheory.StronglyAdapted.indexComap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:20:45.955553+00:00
-- url     : https://prove2.me/submissions/02f0003e-a43d-448a-b3cb-4adff6953c40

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
    StronglyAdapted (𝓕.indexComap hf) (X ∘ f) := fun i ↦ hX (f i)
