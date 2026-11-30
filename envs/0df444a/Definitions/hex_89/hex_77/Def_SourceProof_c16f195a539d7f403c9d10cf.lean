-- Prove2me | Definitions.hex_89.hex_77.Def_SourceProof_c16f195a539d7f403c9d10cf
-- name    : SourceProof_c16f195a539d7f403c9d10cf
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:06:53.711231+00:00
-- url     : https://prove2.me/theorems/89777631-d1f9-5942-ba26-d51906f09221
-- title:
--   Source proof: Tendsto Uniformly convex Tail
-- statement:
--   This module preserves the source proof of Tendsto Uniformly convex Tail in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L357-L373

import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/

@[expose] public section

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

omit [CompleteSpace E] in
theorem _root_.Prove2MeSourceProof.h_c16f195a539d7f403c9d10cf {x : ℕ → E} {xlim : E} (hx : Tendsto x atTop (𝓝 xlim)) :
  TendstoUniformly (fun (n : ℕ) (y : convexTail x) ↦ (y.val) n) (fun _ ↦ xlim) atTop := by
  intro u hu
  rcases Metric.mem_uniformity_dist.mp hu with ⟨ε, εpos, hεu⟩
  have hxε : ∀ᶠ n in atTop, dist (x n) xlim < ε := by
    simpa using hx (Metric.ball_mem_nhds _ εpos)
  rcases Filter.eventually_atTop.mp hxε with ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn y
  apply hεu
  have htail : Set.range (fun m ↦ x (n + m)) ⊆ Metric.ball xlim ε := by
    rintro _ ⟨m, rfl⟩
    simpa using hN (n + m) (le_trans hn (Nat.le_add_right n m))
  have : dist xlim (y.1 n) < ε := by
    simpa [dist_comm] using (convexHull_min htail (convex_ball xlim ε)) (y.2 n)
  simpa only [gt_iff_lt] using this
-- todo: check measurability hypothesis/conclusion


