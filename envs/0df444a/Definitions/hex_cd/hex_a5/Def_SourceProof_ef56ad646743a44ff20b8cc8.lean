-- Prove2me | Definitions.hex_cd.hex_a5.Def_SourceProof_ef56ad646743a44ff20b8cc8
-- name    : SourceProof_ef56ad646743a44ff20b8cc8
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T17:47:07.644705+00:00
-- url     : https://prove2.me/theorems/cda5cae0-b589-45ec-a6c5-f01f608b87f2
-- title:
--   StochLean source theorem: ProbabilityTheory.SimplePredictableRep.integral_indicator_integrator
-- statement:
--   Masking an integrator by an event indicator masks its elementary integral by the same indicator.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Semimartingale/SimplePredictable/IntegratorInitialMask.lean#L26-L31

import Definitions.hex_72.hex_91.Def_StochLean_Probability_Process_Semimartingale_SimplePredictable_IntegralProcess_F000
import Definitions.hex_56.hex_0f.Def_StochLean_Probability_Process_Semimartingale_SimplePredictable_IntegralProcess_F001

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Event masks in the source integrator

These exact finite-sum identities include the initial product and require no
measurability, path regularity or semimartingale hypothesis on the integrator.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {H : ℝ≥0 → Ω → ℝ}

namespace SimplePredictableRep
theorem _root_.Prove2MeSourceProof.h_ef56ad646743a44ff20b8cc8
    (H : SimplePredictableRep F) (X : ℝ≥0 → Ω → ℝ) (s : Set Ω) :
    H.integral (fun t ↦ s.indicator (X t)) = s.indicator (H.integral X) := by
  classical
  funext ω
  by_cases hs : ω ∈ s <;> simp [ProbabilityTheory.SimplePredictableRep.integral, hs]
end SimplePredictableRep

end ProbabilityTheory


