-- Prove2me | Definitions.hex_29.hex_3f.Def_SourceProof_7e8b1bb483b17cef25b3922f
-- name    : SourceProof_7e8b1bb483b17cef25b3922f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:06:51.978131+00:00
-- url     : https://prove2.me/theorems/293f0de3-6c6a-44d7-a477-4b12b6cc1c3d
-- title:
--   Source proof: nhds Within inf principal
-- statement:
--   This module preserves the source proof of nhds Within inf principal in the Left Lim Within development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L24-L26

import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular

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

theorem _root_.Prove2MeSourceProof.h_7e8b1bb483b17cef25b3922f {E : Type*} [TopologicalSpace E] (s t : Set E) (x : E) :
    𝓝[s] x ⊓ 𝓟 t = 𝓝[s ∩ t] x := by
  rw [nhdsWithin, nhdsWithin, inf_assoc, inf_principal, Set.inter_comm]
section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/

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


