-- Prove2me | solution 1 for komlos_L1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:05:45.818189+00:00
-- url     : https://prove2.me/submissions/484dada9-4c66-4ced-a0df-7500b77d9b89

import Definitions.hex_d5.hex_a3.Def_SourceProof_6b0f6adc1f57016c16ca8383
import Definitions.hex_a5.hex_83.Def_BrownianMotion_StochasticIntegral_Komlos_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

theorem solution {f : ℕ → Ω → E} {P : Measure Ω}
    [IsFiniteMeasure P] (hf : UniformIntegrable f 1 P) :
    ∃ (g : ℕ → Ω → E) (glim : Ω → E), MemLp glim 1 P ∧
      (∀ n, g n ∈ convexHull ℝ (Set.range fun m ↦ f (n + m))) ∧
      Tendsto (fun n ↦ eLpNorm (g n - glim) 1 P) atTop (𝓝 0) := by
  first
  | exact Prove2MeSourceProof.h_6b0f6adc1f57016c16ca8383
  | apply Prove2MeSourceProof.h_6b0f6adc1f57016c16ca8383 <;> assumption
