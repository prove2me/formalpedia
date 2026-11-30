-- Prove2me | Definitions.hex_9c.hex_d6.Def_SourceProof_5abd8ef5abbb365343c607a9
-- name    : SourceProof_5abd8ef5abbb365343c607a9
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T22:07:21.997896+00:00
-- url     : https://prove2.me/theorems/9cd69bf3-47a5-4e7c-800e-f3f83c2a32e2
-- title:
--   StochLean source theorem: ProbabilityTheory.IsPoissonProcess.hasCadlagPaths_real
-- statement:
--   The real-valued version of a Poisson counting process has almost surely càdlàg paths.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Poisson/Semimartingale.lean#L39-L44

import Definitions.hex_e8.hex_db.Def_StochLean_Probability_Process_Path_Cadlag_F001
import Definitions.hex_cc.hex_54.Def_StochLean_Probability_Process_Poisson_Basic_F000
import Definitions.hex_00.hex_08.Def_SourceProof_47d6db4d2888183b37773e7b
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # The real-valued Poisson counting process is a semimartingale

Real left limits follow from monotonicity; right continuity is transported from the
canonical counting-process predicate. No cadlag path realization is assumed in addition
to those existing path properties. Adaptedness to the chosen filtration remains explicit.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory.IsPoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0}

theorem _root_.Prove2MeSourceProof.h_5abd8ef5abbb365343c607a9 (hN : IsPoissonProcess N rate P) :
    HasCadlagPaths (fun t ω ↦ (N t ω : ℝ)) P := by
  filter_upwards [(_root_.Prove2MeSourceProof.h_47d6db4d2888183b37773e7b hN), hN.rightContinuousPaths] with ω hm hr
  refine ⟨fun t ↦ ?_, fun t _ ↦ ⟨Function.leftLim (fun s ↦ (N s ω : ℝ)) t, hm.tendsto_leftLim t⟩⟩
  have hcast : Continuous (fun n : ℕ ↦ (n : ℝ)) := continuous_of_discreteTopology
  exact hcast.continuousAt.comp_continuousWithinAt (hr t)
end ProbabilityTheory.IsPoissonProcess


