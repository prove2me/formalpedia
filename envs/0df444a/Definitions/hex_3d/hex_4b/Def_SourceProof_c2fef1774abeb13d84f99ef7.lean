-- Prove2me | Definitions.hex_3d.hex_4b.Def_SourceProof_c2fef1774abeb13d84f99ef7
-- name    : SourceProof_c2fef1774abeb13d84f99ef7
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:06:50.485992+00:00
-- url     : https://prove2.me/theorems/3d4bc967-4892-5c73-86a4-9edb85bbf52a
-- title:
--   Source proof: convex combination bounded
-- statement:
--   This module preserves the source proof of convex combination bounded in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L202-L216

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.UniformSpace.Cauchy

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

theorem _root_.Prove2MeSourceProof.h_c2fef1774abeb13d84f99ef7 {x : ℕ → E}
    {w : ℕ → StdSimplex ℝ ℕ} {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) (n : ℕ) :
    ‖(w n).weights.sum (fun i wi ↦ wi • x i)‖ ≤ M := by
  have h_sum : ‖(w n).weights.sum (fun i wi => wi • x i)‖ ≤
    ∑ i ∈ (w n).weights.support, ((w n).weights i) * ‖x i‖ := by
    rw [Finsupp.sum]
    calc
      _ ≤ ∑ i ∈ (w n).weights.support, ‖(w n).weights i • x i‖ := norm_sum_le _ _
      _ = _ := by simp [norm_smul, abs_of_nonneg ((w n).nonneg _)]
  refine le_trans h_sum (le_trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hx i) ((w n).nonneg i)) ?_)
  rw [← Finset.sum_mul _ _ _]
  have bound : (∑ i ∈ (w n).weights.support, (w n).weights i) ≤ 1 := by
    rw [← (w n).total, Finsupp.sum]
  refine mul_le_of_le_one_left ?_ bound
  exact le_trans (norm_nonneg (x 0)) (hx 0)
variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


