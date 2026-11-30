-- Prove2me | Definitions.hex_39.hex_47.Def_SourceProof_e70760bb16da1487d7b5170e
-- name    : SourceProof_e70760bb16da1487d7b5170e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:16:44.513877+00:00
-- url     : https://prove2.me/theorems/39472fb1-864f-5dbb-b2e5-c47a7bf6511e
-- title:
--   Source proof: bi Inf le coe iff of nhds GT eq bot
-- statement:
--   This module preserves the source proof of bi Inf le coe iff of nhds GT eq bot in the Is Stopping Time development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/IsStoppingTime.lean#L14-L43

import Mathlib.Probability.Process.Stopping


@[expose] public section

namespace MeasureTheory

open Filter Topology in

theorem _root_.Prove2MeSourceProof.h_e70760bb16da1487d7b5170e {ι κ : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {s : Set κ}
    {x : κ → WithTop ι} {i : ι} (hi : 𝓝[>] i = ⊥) :
    ⨅ n ∈ s, x n ≤ i ↔ ∃ n ∈ s, x n ≤ i := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn, hni⟩ ↦ (biInf_le _ hn).trans hni⟩
  by_contra! h_lt
  rcases nhdsGT_eq_bot_iff.1 hi with h_top | ⟨j, hij⟩
  · -- `i` is the top element of `ι`: all the `x n` are `⊤`
    have h_eq : ∀ n ∈ s, x n = ⊤ := by
      intro n hn
      by_contra h_ne
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 h_ne
      have := h_lt n hn
      rw [← hy] at this
      exact absurd (h_top y) (not_le.2 (mod_cast this))
    have : ⨅ n ∈ s, x n = ⊤ := by simp +contextual [h_eq]
    simp [this] at h
  · -- `i` has a successor `j`: all the `x n` are at least `j`
    have h_ge : (j : WithTop ι) ≤ ⨅ n ∈ s, x n := by
      refine le_iInf₂ fun n hn ↦ ?_
      have := h_lt n hn
      cases h : x n with
      | top => simp
      | coe y =>
        rw [h] at this
        exact mod_cast hij.ge_of_gt (mod_cast this)
    exact absurd (h_ge.trans h) (not_le.2 (mod_cast hij.lt))
end MeasureTheory


