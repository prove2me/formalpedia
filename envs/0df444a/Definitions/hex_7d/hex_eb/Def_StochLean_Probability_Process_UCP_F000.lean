-- Prove2me | Definitions.hex_7d.hex_eb.Def_StochLean_Probability_Process_UCP_F000
-- name    : StochLean_Probability_Process_UCP_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T21:56:43.016007+00:00
-- url     : https://prove2.me/theorems/7deb060b-1508-4bb8-998f-e5380001c85e
-- title:
--   StochLean: Probability.Process.UCP F000
-- statement:
--   Defines the compact deviation of two real processes at a sample point as the extended nonnegative supremum of their absolute difference over times up to the given horizon.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/UCP.lean#L31-L32

import Definitions.hex_18.hex_2b.Def_StochLean_Probability_Process_Path_Supremum_F000
import Definitions.hex_d1.hex_52.Def_StochLean_Probability_Process_Path_Supremum_F001
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Uniform convergence on compact time intervals in probability

The compact deviation has an extended nonnegative value, so it never uses a
default real supremum of an unbounded set. Its equality with a countable dense
supremum is proved on right-continuous paths. Measurability is then a theorem,
not an assumption hidden in the definition of an uncountable supremum.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ℝ≥0 → Ω → ℝ}

noncomputable def compactDeviation (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ⨆ (_ : t ≤ T), ENNReal.ofReal ‖X t ω - Y t ω‖
end ProbabilityTheory


