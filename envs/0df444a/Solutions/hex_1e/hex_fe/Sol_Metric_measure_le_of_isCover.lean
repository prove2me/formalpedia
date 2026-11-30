-- Prove2me | solution 1 for Metric.measure_le_of_isCover
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:30:29.672907+00:00
-- url     : https://prove2.me/submissions/6900f49e-9e48-46f8-9c00-92673ac98f2d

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

private theorem closedBall_center_measure (x : E) (r : ℝ≥0∞) :
    μ (closedEBall x r) = μ (closedEBall (0 : E) r) := by
  have htranslate : closedEBall (0 : E) r = (x + ·) ⁻¹' closedEBall x r := by
    ext y
    simp [edist_eq_enorm_sub]
  rw [htranslate, measure_preimage_add]

theorem solution (hC : IsCover ε A C) (hε : ε ≠ 0) :
    μ A ≤ C.encard * μ (closedEBall (0 : E) ε) := by
  rcases C.finite_or_infinite with hfin | hinf
  · calc
      μ A ≤ μ (⋃ x ∈ C, closedEBall x ε) :=
        measure_mono (isCover_iff_subset_iUnion_closedEBall.mp hC)
      _ ≤ ∑' x : C, μ (closedEBall (x : E) ε) := measure_biUnion_le _ hfin.countable _
      _ = C.encard * μ (closedEBall (0 : E) ε) := by
        simp_rw [closedBall_center_measure μ _ (ε : ℝ≥0∞), ENNReal.tsum_const]
        simp
  · have hr : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε
    have hmass := (measure_closedEBall_pos μ (0 : E) hr).ne'
    rw [hinf.encard_eq, ENat.toENNReal_top, ENNReal.top_mul hmass]
    exact le_top

