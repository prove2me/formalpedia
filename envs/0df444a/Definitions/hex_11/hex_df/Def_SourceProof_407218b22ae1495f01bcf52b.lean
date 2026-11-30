-- Prove2me | Definitions.hex_11.hex_df.Def_SourceProof_407218b22ae1495f01bcf52b
-- name    : SourceProof_407218b22ae1495f01bcf52b
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T23:00:56.534385+00:00
-- url     : https://prove2.me/theorems/11df6ddf-771f-48cd-9a2b-b87c093be9d1
-- title:
--   StochLean source theorem: MeasureTheory.stoppedValueWithTerminal_of_top
-- statement:
--   The stopped value with an assigned terminal variable equals that variable when the stopping time is infinite.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Stopping/TerminalValue.lean#L35-L37

import Definitions.hex_a0.hex_9f.Def_StochLean_Probability_Process_Stopping_TerminalValue_F000

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Stopped values with an explicitly supplied value at infinity

Mathlib's finite-time stopped value is retained whenever the stopping time is
finite. At infinity the supplied terminal variable is used instead of the
totalized `untopA` evaluation. Truncated stopped values converge to this owner
when the process has the stated full-half-line terminal limit.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped NNReal Topology

namespace MeasureTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℝ≥0 → Ω → E} {Z : Ω → E} {τ : Ω → WithTop ℝ≥0}

theorem _root_.Prove2MeSourceProof.h_407218b22ae1495f01bcf52b {ω : Ω} (hτ : τ ω = ⊤) :
    stoppedValueWithTerminal X Z τ ω = Z ω := by
  simp only [MeasureTheory.stoppedValueWithTerminal, if_pos hτ]
end MeasureTheory

namespace ProbabilityTheory.Indistinguishable

open MeasureTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ℝ≥0 → Ω → E} {Z W : Ω → E}

end ProbabilityTheory.Indistinguishable


