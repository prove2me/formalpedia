-- Prove2me | Definitions.hex_9a.hex_eb.Def_SourceProof_60ea8ab7fa051a5f3eb8a4eb
-- name    : SourceProof_60ea8ab7fa051a5f3eb8a4eb
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:19:07.973251+00:00
-- url     : https://prove2.me/theorems/9aeb9075-0611-42fb-bf7b-3f5ed6c7056c
-- title:
--   Source proof: index Comap
-- statement:
--   This module preserves the source proof of index Comap in the Filtration development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Filtration.lean#L35-L36

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52

/-
Copyright (c) 2025 Thomas Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Zhu
-/

@[expose] public section

namespace MeasureTheory

section Comp

variable {ι ι' Ω : Type*} [Preorder ι] [Preorder ι'] {mΩ : MeasurableSpace Ω}

variable {𝓕 : Filtration ι mΩ} {f : ι' → ι} (hf : Monotone f)

variable {E : Type*} [TopologicalSpace E] {X : ι → Ω → E}

namespace StronglyAdapted
theorem _root_.Prove2MeSourceProof.h_60ea8ab7fa051a5f3eb8a4eb (hX : StronglyAdapted 𝓕 X) (hf : Monotone f) :
    StronglyAdapted (𝓕.indexComap hf) (X ∘ f) := fun i ↦ hX (f i)
end StronglyAdapted

end Comp

end MeasureTheory


