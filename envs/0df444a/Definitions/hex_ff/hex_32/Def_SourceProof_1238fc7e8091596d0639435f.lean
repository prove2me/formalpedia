-- Prove2me | Definitions.hex_ff.hex_32.Def_SourceProof_1238fc7e8091596d0639435f
-- name    : SourceProof_1238fc7e8091596d0639435f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T23:13:59.373972+00:00
-- url     : https://prove2.me/theorems/ff323141-3fc5-4f83-a806-c5f142a108aa
-- title:
--   StochLean source theorem: ProbabilityTheory.nextLargeJump_le_of_jump
-- statement:
--   If the norm of a jump at time $t$ exceeds the threshold and $t$ strictly follows the preceding random time, the next large-jump time is at most $t$.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Stopping/LargeJumpTimes.lean#L77-L80

import Definitions.hex_f8.hex_fe.Def_StochLean_Probability_Process_Stopping_LargeJumpTimes_F000

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # The next actual large jump after a stopping time

The owner `nextLargeJump` is the extended infimum of actual strict large-jump candidates strictly
after the supplied time. The starting time may be infinite, in which case the result is infinite.
For cadlag paths and a positive threshold, local finiteness guarantees that a finite value is an
actual large jump strictly after the starting time, rather than merely a limiting candidate.

Open sublevel events are expressed with a countable dense intermediary between the starting time
and the candidate jump. The existing deterministic open-interval jump event then supplies their
measurability; right continuity of the filtration gives the stopping-time property.
-/

@[expose] public section

open MeasureTheory Filter Set TopologicalSpace
open scoped NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*}

variable {X : ℝ≥0 → Ω → ℝ} {b : ℝ} {σ η : Ω → WithTop ℝ≥0} {ω : Ω}

theorem _root_.Prove2MeSourceProof.h_1238fc7e8091596d0639435f {t : ℝ≥0}
    (hσt : σ ω < (t : WithTop ℝ≥0)) (ht : b < ‖jumpProcess X t ω‖) :
    nextLargeJump X b σ ω ≤ (t : WithTop ℝ≥0) :=
  iInf_le_of_le t (iInf_le_of_le ⟨hσt, ht⟩ le_rfl)
end ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {b : ℝ}

end MeasureTheory


