-- Prove2me | Definitions.hex_ae.hex_d6.Def_SourceProof_2e30df4bf39f89baaefd8aab
-- name    : SourceProof_2e30df4bf39f89baaefd8aab
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T07:59:24.642852+00:00
-- url     : https://prove2.me/theorems/aed6cfa6-cf41-5c8a-84f4-8ca104715fa9
-- title:
--   StochLean source theorem: ProbabilityTheory.StoppingTimePartition.zero_le_sampledFiltration
-- statement:
--   The initial sigma-algebra of the original filtration is contained in every sigma-algebra of the sampled filtration.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Partition/Sampling.lean#L57-L59

import Definitions.hex_bf.hex_6b.Def_StochLean_Probability_Process_Partition_Sampling_F001

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Discrete sampling on a source stopping-time partition

The finite ordered endpoint family is extended constantly after its last index. Its canonical
stopping sigma-fields and sampled process are then indexed by natural numbers, so the existing
discrete martingale and integral owners can be reused without a second finite-index calculus.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory.StoppingTimePartition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

theorem _root_.Prove2MeSourceProof.h_2e30df4bf39f89baaefd8aab (π : StoppingTimePartition F) (n : ℕ) :
    F 0 ≤ π.sampledFiltration n :=
  (π.pointNat n).isStoppingTime.le_measurableSpace_of_const_le (fun _ ↦ bot_le)
variable {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} [IsFiniteMeasure P]

variable [SigmaFiniteFiltration P F]

end ProbabilityTheory.StoppingTimePartition


