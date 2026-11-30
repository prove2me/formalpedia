-- Prove2me | Definitions.hex_34.hex_3a.Def_SourceProof_8db4335308fcb07f2558487f
-- name    : SourceProof_8db4335308fcb07f2558487f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T12:46:00.639151+00:00
-- url     : https://prove2.me/theorems/343a955d-686a-4d30-829a-3462f283a55f
-- title:
--   StochLean source theorem: ProbabilityTheory.SimplePredictableRep.discreteCoefficient_fin
-- statement:
--   The discrete coefficient at index $i+1$ of a simple predictable representation equals the coefficient of its cell indexed by $i$.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Semimartingale/SimplePredictable/Sampling.lean#L35-L37

import Definitions.hex_63.hex_d3.Def_StochLean_Probability_Process_Semimartingale_SimplePredictable_Sampling_F000

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # The elementary integral as an existing discrete predictable integral

The coefficient at index `n + 1` is measurable at the original left stopping endpoint, even
when the integrator is stopped at a deterministic horizon. No deterministic bound on the
partition endpoints, or change to their sigma-fields, is imposed.
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal ENNReal BigOperators

namespace ProbabilityTheory.SimplePredictableRep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

theorem _root_.Prove2MeSourceProof.h_8db4335308fcb07f2558487f (H : SimplePredictableRep F) (i : Fin H.partition.size) :
    H.discreteCoefficient (i + 1) = H.coefficient i := by
  simp only [ProbabilityTheory.SimplePredictableRep.discreteCoefficient, dif_pos i.isLt]
end ProbabilityTheory.SimplePredictableRep


