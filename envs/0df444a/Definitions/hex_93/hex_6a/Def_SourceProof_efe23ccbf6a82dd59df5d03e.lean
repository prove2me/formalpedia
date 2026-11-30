-- Prove2me | Definitions.hex_93.hex_6a.Def_SourceProof_efe23ccbf6a82dd59df5d03e
-- name    : SourceProof_efe23ccbf6a82dd59df5d03e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T17:47:14.945955+00:00
-- url     : https://prove2.me/theorems/936ab55b-8d43-4eca-8b39-e16824ceb4ee
-- title:
--   StochLean source theorem: ProbabilityTheory.StoppingTimePartition.leftRiemannSumProcess_sub_integrand
-- statement:
--   The left Riemann sum process is additive with respect to subtraction of integrands.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Partition/LeftSamplingAlgebra.lean#L24-L29

import Definitions.hex_86.hex_b1.Def_StochLean_Probability_Process_Partition_LeftSampling_F000
import Definitions.hex_f0.hex_45.Def_StochLean_Probability_Process_Partition_LeftSampling_F001
import Definitions.hex_5d.hex_a1.Def_StochLean_Probability_Process_Partition_LeftSampling_F002

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Algebra of increment-only left Riemann sums

These pointwise identities impose no regularity or measurability assumptions.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.StoppingTimePartition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

theorem _root_.Prove2MeSourceProof.h_efe23ccbf6a82dd59df5d03e (π : StoppingTimePartition F)
    (Y Z X : ℝ≥0 → Ω → ℝ) :
    π.leftRiemannSumProcess (Y - Z) X =
      π.leftRiemannSumProcess Y X - π.leftRiemannSumProcess Z X := by
  funext t ω
  simp only [ProbabilityTheory.StoppingTimePartition.leftRiemannSumProcess, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
end ProbabilityTheory.StoppingTimePartition


