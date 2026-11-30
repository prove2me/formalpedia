-- Prove2me | Definitions.hex_ff.hex_f1.Def_SourceProof_a375b8343512a1ac3ba084d9
-- name    : SourceProof_a375b8343512a1ac3ba084d9
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:56:16.101225+00:00
-- url     : https://prove2.me/theorems/fff1cbd8-0678-42a4-a740-5869e846d592
-- title:
--   Source proof: left Lim Within eq of nhds LT eq bot
-- statement:
--   This module preserves the source proof of left Lim Within eq of nhds LT eq bot in the Left Lim Within development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L112-L116

import Definitions.hex_cf.hex_62.Def_SourceProof_18c47b358b896fbe58305413

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/

@[expose] public section

open Set Filter

open Topology

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/


theorem _root_.Prove2MeSourceProof.h_a375b8343512a1ac3ba084d9 [TopologicalSpace α] [OrderTopology α] (f : α → β)
    (s : Set α) {a : α} (h : 𝓝[<] a = ⊥) : leftLimWithin f s a = f a :=
  _root_.Prove2MeSourceProof.h_18c47b358b896fbe58305413 f (eq_bot_mono (nhdsWithin_mono _ inter_subset_left) h)
/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

/-! ### Behaviour at infinity -/

end

open Function

namespace Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]

end Monotone

namespace Antitone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Antitone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]

end Antitone


