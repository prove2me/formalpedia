-- Prove2me | Definitions.hex_e2.hex_42.Def_StochLean_Probability_Process_Stopping_Approximation_F001
-- name    : StochLean_Probability_Process_Stopping_Approximation_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T00:31:16.260197+00:00
-- url     : https://prove2.me/theorems/e242ad18-7556-4e33-86b7-989c6b33cf48
-- title:
--   StochLean: Probability.Process.Stopping.Approximation F001
-- statement:
--   Countable-range upper approximation, capped at a deterministic finite horizon.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Stopping/Approximation.lean#L97-L101

import Definitions.hex_c8.hex_66.Def_StochLean_Probability_Process_Measurability_Progressive_F000
import Definitions.hex_b1.hex_49.Def_StochLean_Probability_Process_Stopping_Finite_F001
import Definitions.hex_20.hex_a5.Def_StochLean_Probability_Process_Stopping_Finite_F002
import Definitions.hex_28.hex_bc.Def_StochLean_Probability_Process_Stopping_Finite_F003
import Definitions.hex_1c.hex_eb.Def_StochLean_Probability_Process_Stopping_Finite_F004
import Definitions.hex_47.hex_9e.Def_StochLean_Probability_Process_Stopping_Finite_F006
import Definitions.hex_ee.hex_aa.Def_SourceProof_8d231227f004d115d9169458

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Upper-grid approximations of finite stopping times

These generic helpers were originally used in the Brownian strong Markov
proof. They now live at the stopping-time owner so optional sampling and
localization reuse the same construction. Existing public names are retained.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

namespace FiniteStoppingTime

variable {F : Filtration ℝ≥0 mΩ}

/-- Countable-range upper approximation, capped at a deterministic finite horizon. -/
noncomputable def upperApprox (τ : FiniteStoppingTime F) (T : ℝ≥0) (n : ℕ) :
    FiniteStoppingTime F :=
  (⟨fun ω ↦ rightGrid n (τ ω), _root_.Prove2MeSourceProof.h_8d231227f004d115d9169458 τ.isStoppingTime n⟩ :
    FiniteStoppingTime F).min (const F T)
end FiniteStoppingTime

end ProbabilityTheory


