-- Prove2me | solution 1 for exists_stdSimplex_of_mem_convexTail_reindexed
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:01:19.328051+00:00
-- url     : https://prove2.me/submissions/40140b1f-1d37-471b-8570-7713cce6985f

import Definitions.hex_53.hex_5c.Def_SourceProof_903eaf40ceb02a50e8a6528a
import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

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


variable [AddCommGroup E] [Module ℝ E]

theorem solution {x g : ℕ → E} (hg : g ∈ convexTail x) (n : ℕ) :
  ∃ w : StdSimplex ℝ ℕ, g n = w.weights.sum (fun i wi ↦ wi • x i) ∧ ∀ m < n, w.weights m = 0 := by
  first
  | exact Prove2MeSourceProof.h_903eaf40ceb02a50e8a6528a
  | apply Prove2MeSourceProof.h_903eaf40ceb02a50e8a6528a <;> assumption
