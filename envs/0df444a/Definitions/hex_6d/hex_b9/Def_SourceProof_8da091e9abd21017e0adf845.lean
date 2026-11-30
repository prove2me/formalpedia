-- Prove2me | Definitions.hex_6d.hex_b9.Def_SourceProof_8da091e9abd21017e0adf845
-- name    : SourceProof_8da091e9abd21017e0adf845
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T23:14:00.597819+00:00
-- url     : https://prove2.me/theorems/6db9c2d0-b746-4832-8160-2b0fd97a8beb
-- title:
--   StochLean source theorem: ProbabilityTheory.IsCagladPath.tendsto_rightLimitProcess_nhdsLT
-- statement:
--   For a càglàd sample path, its right-limit process converges from the left to the original path value at each time.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Path/RightLimit.lean#L36-L39

import Definitions.hex_c3.hex_1e.Def_StochLean_Probability_Process_Path_RightLimit_F000
import Definitions.hex_bc.hex_e0.Def_SourceProof_f57c14a93ac13a6c23d17b04

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # The right-limit process of a caglad input

Mathlib owns the strict-right-limit selector. Its limit and reconstruction identities
are proved on the caglad path domain. In general `H_(0+)` differs from `H_0`, so this
transformation is not a modification and does not normalize or overwrite the source initial value.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ℝ≥0 → Ω → ℝ}

namespace IsCagladPath
theorem _root_.Prove2MeSourceProof.h_8da091e9abd21017e0adf845 {ω : Ω}
    (hX : IsCagladPath (X · ω)) (t : ℝ≥0) :
    Tendsto (rightLimitProcess X · ω) (𝓝[<] t) (𝓝 (X t ω)) :=
  (_root_.Prove2MeSourceProof.h_f57c14a93ac13a6c23d17b04 (hX.1 t))
end IsCagladPath

end ProbabilityTheory


