-- Prove2me | solution 1 for LevyStochCalc.Ito.JumpFormula.ae_forall_jumpSum_eq_cappedJumpSum
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:49:51.776249+00:00
-- url     : https://prove2.me/submissions/875c1cb3-c4c9-4fb1-a117-600651c0ed5e

import Definitions.hex_9a.hex_d5.Def_SourceProof_aa14aa5b3b0793b432551cdc

import Definitions.hex_90.hex_ee.Def_LevyStochCalc_Ito_JumpFormulaFiniteActivityJumpSide_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The jump side of the finite-activity Itô–Lévy formula

Capping the arrival times of a mark set at the horizon leaves an increasing chain of stopping
times starting at the origin, and strictly between two consecutive capped arrival times the
accumulated jumps are constant, so the jump path is its continuous part translated by them. The
jump sum of the telescope over that chain is therefore the sum, over the strictly monotone
enumeration of the window's atom times, of the increments of the state function across the jumps,
read at the left limits of the path, both for the state coordinates themselves and after
prepending coordinates to them.

## References

* Applebaum, *Lévy Processes and Stochastic Calculus*, 2009, Theorem 4.4.7, §6.2.
* Ikeda–Watanabe, *SDEs and Diffusion Processes*, 1989, §II.5, §IV.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Ito.JumpFormula

universe u v

section CappedChain

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
  {W : LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion P d}
  {coeffs : LevyStochCalc.Ito.Setting.JumpDiffusionCoeffs n d E} {x₀ : Fin n → ℝ}

variable (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν) (A : Set E)

variable {N A}

theorem _root_.solution     [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
    (X : LevyStochCalc.Ito.Setting.JumpDiffusion W N coeffs x₀) (hA : MeasurableSet A)
    (hAν : ν A ≠ ⊤) (T : ℝ) :
    ∀ᵐ ω ∂P, ∀ (k : ℕ) (s : ℝ), cappedJumpTime N A T k ω < ((s : ℝ) : WithTop ℝ) →
      ((s : ℝ) : WithTop ℝ) < cappedJumpTime N A T (k + 1) ω →
      ∀ i : Fin n, LevyStochCalc.Ito.JumpSplitting.jumpSum X A s ω i
        = cappedJumpSum X A T k ω i := by
  first
  | exact Prove2MeSourceProof.h_aa14aa5b3b0793b432551cdc
  | apply Prove2MeSourceProof.h_aa14aa5b3b0793b432551cdc <;> assumption

