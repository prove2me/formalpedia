-- Prove2me | solution 1 for Metric.measure_div_le_externalCoveringNumber
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:46:02.879219+00:00
-- url     : https://prove2.me/submissions/d5225bd3-007e-4376-a48b-0dc313aa869d

import Theorems.hex_3a.hex_60.Thm_Metric_measure_le_externalCoveringNumber_mul
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.NormNum

/-
The measure estimates follow Rémy Degenne's BrownianMotion/Continuity/CoveringNumber.lean
at revision 8fd8dc52830cdd07cf9cc8eadd533e284425fa6f (Apache-2.0).
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

theorem solution (A : Set E) (hε : ε ≠ 0) :
    μ A / μ (closedEBall (0 : E) ε) ≤ externalCoveringNumber ε A :=
  ENNReal.div_le_of_le_mul (Metric.measure_le_externalCoveringNumber_mul μ A hε)

