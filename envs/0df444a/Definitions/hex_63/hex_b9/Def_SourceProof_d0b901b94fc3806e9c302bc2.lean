-- Prove2me | Definitions.hex_63.hex_b9.Def_SourceProof_d0b901b94fc3806e9c302bc2
-- name    : SourceProof_d0b901b94fc3806e9c302bc2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T17:40:21.988318+00:00
-- url     : https://prove2.me/theorems/63b99140-cb69-5ce7-bd55-094d68e4d796
-- title:
--   StochLean source theorem: ProbabilityTheory.IsSimplePredictable.elementaryIntegralProcess_stoppedProcess
-- statement:
--   The elementary integral process against a stopped integrator equals the stopped elementary integral process.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Semimartingale/SimplePredictable/IntegralProcessStopping.lean#L51-L55

import Definitions.hex_72.hex_91.Def_StochLean_Probability_Process_Semimartingale_SimplePredictable_IntegralProcess_F000
import Definitions.hex_56.hex_0f.Def_StochLean_Probability_Process_Semimartingale_SimplePredictable_IntegralProcess_F001
import Definitions.hex_c3.hex_fa.Def_StochLean_Probability_Process_Semimartingale_SimplePredictable_Stopping_F000
import Definitions.hex_50.hex_79.Def_SourceProof_5b100e4daa8b4172c8e4c869

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Stopping the source elementary integral process

The integrator-stopping identity is pathwise even for an arbitrary raw random time,
possibly infinite. The integrand-cutoff identity additionally needs a stopping time
to keep the cutoff in the source simple predictable class. Cutoff is not frozen stopping.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

namespace IsSimplePredictable

variable {H : ℝ≥0 → Ω → ℝ}

theorem _root_.Prove2MeSourceProof.h_d0b901b94fc3806e9c302bc2 (hH : IsSimplePredictable H F)
    (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    hH.elementaryIntegralProcess (stoppedProcess X τ) =
      stoppedProcess (hH.elementaryIntegralProcess X) τ :=
  (_root_.Prove2MeSourceProof.h_5b100e4daa8b4172c8e4c869 hH.choose) X τ
end IsSimplePredictable
end ProbabilityTheory


