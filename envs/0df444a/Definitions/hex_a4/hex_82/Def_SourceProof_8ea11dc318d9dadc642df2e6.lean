-- Prove2me | Definitions.hex_a4.hex_82.Def_SourceProof_8ea11dc318d9dadc642df2e6
-- name    : SourceProof_8ea11dc318d9dadc642df2e6
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T19:16:27.414293+00:00
-- url     : https://prove2.me/theorems/a482fbac-c8cb-4003-b0c2-f6ba9885d611
-- title:
--   StochLean source theorem: MeasureTheory.integrable_pathwiseQuadraticVariation
-- statement:
--   The discrete-time pathwise quadratic variation is integrable at each finite time when the squared increments are integrable.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Martingale/QuadraticVariation.lean#L80-L84

import Definitions.hex_61.hex_e5.Def_StochLean_Probability_Martingale_QuadraticVariation_F000
import Definitions.hex_f9.hex_64.Def_SourceProof_83bfe2ab7b5ac3b55345c1e4

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Quadratic variation and predictable bracket in discrete time

The pathwise quadratic variation `[M]` and the predictable bracket `⟨M⟩` are deliberately
different definitions.  The latter is the Doob predictable part (compensator) of the former.
-/

@[expose] public section

open scoped BigOperators ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

theorem _root_.Prove2MeSourceProof.h_8ea11dc318d9dadc642df2e6 {M : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hΔ : ∀ k, Integrable ((M (k + 1) - M k) ^ 2) μ) (n : ℕ) :
    Integrable (pathwiseQuadraticVariation M n) μ := by
  rw [_root_.Prove2MeSourceProof.h_83bfe2ab7b5ac3b55345c1e4]
  exact integrable_finsetSum' _ fun k _ => hΔ k
end MeasureTheory


