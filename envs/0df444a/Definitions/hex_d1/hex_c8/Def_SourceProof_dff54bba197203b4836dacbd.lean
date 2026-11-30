-- Prove2me | Definitions.hex_d1.hex_c8.Def_SourceProof_dff54bba197203b4836dacbd
-- name    : SourceProof_dff54bba197203b4836dacbd
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:16:38.724423+00:00
-- url     : https://prove2.me/theorems/d1c8d8a9-a596-4792-870d-9a93685823c7
-- title:
--   Source proof: exists std Simplex of mem convex Hull
-- statement:
--   This module preserves the source proof of exists std Simplex of mem convex Hull in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L125-L145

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

theorem _root_.Prove2MeSourceProof.h_dff54bba197203b4836dacbd {M ι : Type*} [AddCommGroup E] [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [Module M E] {s : ι → E} {x : E}
    (hx : x ∈ convexHull M (Set.range s)) :
    ∃ (w : StdSimplex M ι), x = w.weights.sum (fun i wi ↦ wi • s i) := by
  classical
  rw [mem_convexHull_iff] at hx
  specialize hx {y | ∃ w : StdSimplex M ι, y = w.weights.sum (fun i wi => wi • s i)} ?_ ?_
  · rintro _ ⟨i, rfl⟩
    use StdSimplex.single i
    simp
  · rintro x ⟨w₁, hw₁⟩ y ⟨w₂, hw₂⟩ a b ha hb hab
    use (StdSimplex.duple w₁ w₂ ha hb hab).join
    simp only [StdSimplex.join, StdSimplex.duple]
    repeat rw [Finsupp.sum_add_index (by simp) (fun _ _ _ _ ↦ Module.add_smul _ _ _)]
    have aux (c : M) (w : StdSimplex M ι) : c • (w.weights.sum fun i wi ↦ wi • s i)
      = ((Finsupp.single w c).sum fun d r ↦ r • d.weights).sum fun i wi ↦ wi • s i := by
      simp only [zero_smul, Finsupp.sum_single_index]
      rw [Finsupp.sum_smul_index (by simp only [zero_smul, implies_true])]
      simp_rw [mul_smul, ← Finsupp.smul_sum]
    simp [aux, hw₁, hw₂]
  exact hx
section Module
variable [AddCommGroup E] [Module ℝ E]

end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


