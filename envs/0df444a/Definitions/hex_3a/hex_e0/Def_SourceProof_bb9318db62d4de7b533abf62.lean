-- Prove2me | Definitions.hex_3a.hex_e0.Def_SourceProof_bb9318db62d4de7b533abf62
-- name    : SourceProof_bb9318db62d4de7b533abf62
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T18:37:51.000308+00:00
-- url     : https://prove2.me/theorems/3ae04d55-af8f-405f-a7fd-a2d192c42f04
-- title:
--   StochLean source theorem: ProbabilityTheory.IsCadlagPath.eVariationOn_large_jump_sum_le
-- statement:
--   Extended compact variation is dominated before taking any real-valued conversion. The bound is the actual absolute large-jump sum at that horizon.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Analysis/PathVariation/LargeJumpSum.lean#L240-L250

import Batteries.Tactic.OpenPrivate
import Definitions.hex_9d.hex_d0.Def_StochLean_Analysis_PathVariation_LargeJumpSum_F000

open private StochLean.variation_cumulative_le_abs_sum_of_locally_finite finite_support_large_jump_weights variation_cumulative_le_abs_sum_of_locally_finite from Definitions.hex_9d.hex_d0.Def_StochLean_Analysis_PathVariation_LargeJumpSum_F000
/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Actual cumulative large jumps of a cadlag path

The sums are the ordinary `tsum` over the actual positive-time interval.
On each compact horizon, cadlag large-jump finiteness identifies them with
an existing finite cumulative step sum. This proves path regularity and
the exact jumps without any global absolute-summability hypothesis.

The signed sum has compact variation bounded by the actual absolute jump
sum. Time zero is excluded from both sums, regardless of the original
initial value; the positive-time residual jumps have norm at most the
threshold. No adaptedness, measurability, stopping-time, or integrability
claim is made in this deterministic module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

namespace StochLean

end StochLean

namespace ProbabilityTheory

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {b : ℝ}

namespace IsCadlagPath

theorem _root_.Prove2MeSourceProof.h_bb9318db62d4de7b533abf62 (hX : IsCadlagPath (X · ω))
    (hb : 0 < b) (T : ℝ≥0) :
    eVariationOn (fun t : ℝ≥0 ↦ ∑' s : Ioc 0 t,
      if b < ‖jumpProcess X s ω‖ then jumpProcess X s ω else 0) (Icc 0 T) ≤
      ENNReal.ofReal (∑' s : Ioc 0 T,
        if b < ‖jumpProcess X s ω‖ then ‖jumpProcess X s ω‖ else 0) := by
  simpa only [abs_ite, Real.norm_eq_abs, abs_zero] using
    StochLean.variation_cumulative_le_abs_sum_of_locally_finite
      (finite_support_large_jump_weights hX hb) T
end IsCadlagPath

end ProbabilityTheory


