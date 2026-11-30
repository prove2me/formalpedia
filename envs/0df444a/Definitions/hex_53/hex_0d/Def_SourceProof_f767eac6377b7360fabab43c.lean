-- Prove2me | Definitions.hex_53.hex_0d.Def_SourceProof_f767eac6377b7360fabab43c
-- name    : SourceProof_f767eac6377b7360fabab43c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:20:44.673776+00:00
-- url     : https://prove2.me/theorems/530d0d15-3571-5b20-8f06-82ec18c50686
-- title:
--   Source proof: continuous Within At left Lim Within Iic of dense
-- statement:
--   This module preserves the source proof of continuous Within At left Lim Within Iic of dense in the Left Lim Within development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L265-L301

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Definitions.hex_cf.hex_62.Def_SourceProof_18c47b358b896fbe58305413
import Definitions.hex_29.hex_3f.Def_SourceProof_7e8b1bb483b17cef25b3922f
import Definitions.hex_f3.hex_85.Def_SourceProof_be6fbd85f9424b4be60cda00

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

/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/


theorem _root_.Prove2MeSourceProof.h_f767eac6377b7360fabab43c [TopologicalSpace α] [OrderTopology α]
    [T3Space β] {f : α → β} {s : Set α} {a : α} (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[<] a, 𝓝[<] c = ⊥ → c ∈ s)
    (h : Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 (leftLimWithin f s a)))
    (hlim : ∀ᶠ c in 𝓝[<] a, Tendsto f (𝓝[Iio c ∩ s] c) (𝓝 (leftLimWithin f s c))) :
    ContinuousWithinAt (leftLimWithin f s) (Iic a) a := by
  rw [← continuousWithinAt_Iio_iff_Iic]
  by_cases ha : ∃ b, b < a
  swap
  · have hempty : Set.Iio a = ∅ := Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ ha ⟨u, hu⟩
    simp [ContinuousWithinAt, hempty]
  apply (closed_nhds_basis (Function.leftLimWithin f s a)).tendsto_right_iff.2
  rintro V ⟨V_mem, V_closed⟩
  have hev : ∀ᶠ x in 𝓝[<] a ⊓ 𝓟 s, f x ∈ V := by
    rw [_root_.Prove2MeSourceProof.h_7e8b1bb483b17cef25b3922f]; exact h.eventually V_mem
  obtain ⟨u, hua, hu⟩ := (nhdsLT_basis_of_exists_lt ha).eventually_iff.1
    (Filter.eventually_inf_principal.1 hev)
  filter_upwards [Ioo_mem_nhdsLT hua, hlim, hs'] with c hc hlimc hcs
  -- if `c` is isolated on the left, then `leftLimWithin f s c = f c` and `c ∈ s`
  rcases eq_or_neBot (𝓝[<] c) with h'c | h'c
  · have h''c : 𝓝[Iio c ∩ s] c = ⊥ := eq_bot_mono (nhdsWithin_mono _ inter_subset_left) h'c
    simpa [_root_.Prove2MeSourceProof.h_18c47b358b896fbe58305413 _ h''c] using hu hc (hcs h'c)
  have hne := _root_.Prove2MeSourceProof.h_be6fbd85f9424b4be60cda00 hs c
  refine V_closed.mem_of_tendsto hlimc ?_
  rw [← _root_.Prove2MeSourceProof.h_7e8b1bb483b17cef25b3922f]
  refine Filter.eventually_inf_principal.2 ?_
  filter_upwards [Ioo_mem_nhdsLT hc.1] with x hx hxs
  grind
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


