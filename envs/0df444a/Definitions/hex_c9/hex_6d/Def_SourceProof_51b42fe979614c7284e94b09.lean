-- Prove2me | Definitions.hex_c9.hex_6d.Def_SourceProof_51b42fe979614c7284e94b09
-- name    : SourceProof_51b42fe979614c7284e94b09
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T23:26:52.535426+00:00
-- url     : https://prove2.me/theorems/c96d4c8f-5e8e-4a85-a813-df877cc0bd45
-- title:
--   StochLean source theorem: ProbabilityTheory.StoppingTimePartition.coe_truncateSequence_terminal
-- statement:
--   The terminal time of a partition obtained by truncating an increasing sequence of stopping times is the minimum of the horizon and the last retained time.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Partition/TruncateSequence.lean#L63-L66

import Definitions.hex_3f.hex_47.Def_SourceProof_981f4cb9175c2d7c9fab48f7

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Finite capped partitions of an increasing stopping sequence

All `n` cells, including the first one, are retained. Stopping times may be infinite;
the finite cap gives everywhere-finite endpoints and repeated capped endpoints are legal.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.StoppingTimePartition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

variable (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ n, IsStoppingTime F (τ n))
  (hm : ∀ ω, Monotone (τ · ω)) (h0 : ∀ ω, τ 0 ω = 0) (n : ℕ) (T : ℝ≥0)

theorem _root_.Prove2MeSourceProof.h_51b42fe979614c7284e94b09 (ω : Ω) :
    ((truncateSequence τ hτ hm h0 n T).terminal ω : WithTop ℝ≥0) =
      min (T : WithTop ℝ≥0) (τ n ω) :=
  _root_.Prove2MeSourceProof.h_981f4cb9175c2d7c9fab48f7 τ hτ hm h0 n T (Fin.last n) ω
end ProbabilityTheory.StoppingTimePartition


