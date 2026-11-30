-- Prove2me | Definitions.hex_7a.hex_06.Def_StochLean_Probability_Process_Partition_SquareSums_F000
-- name    : StochLean_Probability_Process_Partition_SquareSums_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T16:40:59.693484+00:00
-- url     : https://prove2.me/theorems/7a065751-fe71-5ef2-aa57-a9c212f1de9a
-- title:
--   StochLean: Probability.Process.Partition.SquareSums F000
-- statement:
--   Defines the quadratic variation sum process as the squared initial value plus the pathwise quadratic sum over the stopping-time partition with the path stopped at the evaluation time.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Partition/SquareSums.lean#L26-L28

import Definitions.hex_86.hex_b1.Def_StochLean_Probability_Process_Partition_LeftSampling_F000
import Definitions.hex_f0.hex_45.Def_StochLean_Probability_Process_Partition_LeftSampling_F001
import Definitions.hex_5d.hex_a1.Def_StochLean_Probability_Process_Partition_LeftSampling_F002

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Raw square-increment sums on stopping-time partitions

The pure deterministic square-sum owner is reused pathwise. The source initial
square is added exactly once. The telescoping identity is valid for arbitrary
real paths and repeated endpoints; no regularity hypothesis is required.
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace ProbabilityTheory.StoppingTimePartition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

def quadraticVariationSumProcess (π : StoppingTimePartition F) (X : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ := fun t ω ↦ (X 0 ω) ^ 2 +
      StochLean.quadraticVariationSum (π.path ω) (fun u ↦ X (min u t) ω)
end ProbabilityTheory.StoppingTimePartition


