-- Prove2me | solution 1 for Metric.packingNumber_mul_le_measure
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:38:10.986385+00:00
-- url     : https://prove2.me/submissions/4e89896a-0f9c-492c-88a3-a7d8b9189ac6

import Theorems.hex_ce.hex_a0.Thm_Metric_le_measure_of_isSeparated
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

theorem solution (A : Set E) (ε : ℝ≥0) :
    packingNumber ε A * μ (closedEBall (0 : E) (ε / 2))
      ≤ μ (A + closedEBall (0 : E) (ε / 2)) := by
  simp_rw [packingNumber, ENat.toENNReal_iSup, ENNReal.iSup_mul]
  refine iSup_le fun C => iSup₂_le fun hsub hsep => ?_
  exact Metric.le_measure_of_isSeparated μ hsep hsub

