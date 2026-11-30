-- Prove2me | solution 1 for nhdsWithin_Iio_inter_neBot_of_exists_lt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:38:32.062342+00:00
-- url     : https://prove2.me/submissions/471df956-49f2-4bb3-9202-a9450eab5b0d

import Theorems.hex_e4.hex_90.Thm_continuousWithinAt_rightLimWithin_Ici
import Theorems.hex_3f.hex_b5.Thm_nhdsWithin_Iio_inter_neBot_of_nhdsLT_neBot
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


open Set Filter

open Topology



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


theorem solution
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] {s : Set α} (hs : Dense s) {a : α}
    (ha : ∃ b, b < a) :
    (𝓝[Set.Iio a ∩ s] a).NeBot :=
  have := nhdsLT_neBot_of_exists_lt ha
  nhdsWithin_Iio_inter_neBot_of_nhdsLT_neBot hs a
/-! ### Behaviour at infinity -/
