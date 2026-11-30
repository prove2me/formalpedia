-- Prove2me | Definitions.hex_15.hex_ba.Def_SourceProof_d23ff5479f0301df9bb337e0
-- name    : SourceProof_d23ff5479f0301df9bb337e0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T21:58:33.380677+00:00
-- url     : https://prove2.me/theorems/15ba88a6-ba9a-4211-84c7-8a96024bde96
-- title:
--   StochLean source theorem: ProbabilityTheory.StoppingTimePartition.Refines.refl
-- statement:
--   Every stopping-time partition refines itself.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Partition/Refinement.lean#L32-L33

import Definitions.hex_1e.hex_b5.Def_StochLean_Probability_Process_Partition_Refinement_F000

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Common refinements of finite stopping-time partitions

Refinement is pathwise endpoint inclusion, so random coincidences and repeated endpoints
are allowed. Splitting at one finite stopping time uses only minima and maxima of stopping
times. The witness construction is deliberately nonminimal; it requires no measurable sorting
choice and does not impose boundedness or additional conditions on the filtration.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory.StoppingTimePartition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

namespace Refines
theorem _root_.Prove2MeSourceProof.h_d23ff5479f0301df9bb337e0 (π : StoppingTimePartition F) : π.Refines π :=
  fun _ i ↦ ⟨i, rfl⟩
end Refines

end ProbabilityTheory.StoppingTimePartition


