-- Prove2me | solution 1 for Metric.measure_le_externalCoveringNumber_mul
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:38:12.418121+00:00
-- url     : https://prove2.me/submissions/9fa0c2e5-ead4-4e71-8b6b-6922ddd63ae1

import Theorems.hex_1e.hex_fe.Thm_Metric_measure_le_of_isCover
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
    μ A ≤ externalCoveringNumber ε A * μ (closedEBall (0 : E) ε) := by
  rw [externalCoveringNumber]
  let Covers := {C : Set E | IsCover ε A C}
  change _ ≤ (⨅ C ∈ Covers, C.encard).toENNReal * _
  rw [← iInf_subtype'']
  let _ : Nonempty Covers := ⟨⟨A, by simp [Covers]⟩⟩
  obtain ⟨C, hmin⟩ := ENat.exists_eq_iInf (fun C : Covers => (C : Set E).encard)
  rw [← hmin]
  exact Metric.measure_le_of_isCover μ C.2 hε

