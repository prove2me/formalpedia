-- Prove2me | Definitions.hex_f0.hex_19.Def_Besicovitch_Rectifiability_Straight
-- name    : Besicovitch_Rectifiability_Straight
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:09:49.326818+00:00
-- url     : https://prove2.me/theorems/f019ab51-3179-5dee-8639-7269752113f1
-- title:
--   Straight
-- statement:
--   Definitions and structural lemmas for Straight, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Straight.lean

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.CDF
public import Mathlib.Topology.MetricSpace.Thickening
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology
namespace Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
omit [BorelSpace X] in
/-- Straightness passes to a smaller measure. -/
theorem IsStraightMeasure.mono {μ ν : Measure X}
    (hμ : IsStraightMeasure μ)
    (hν : ν ≤ μ) : IsStraightMeasure ν := by
  intro s hs
  exact (hν s).trans (hμ s hs)
omit [BorelSpace X] in
/-- Every restriction of a straight measure is straight. -/
theorem IsStraightMeasure.restrict {μ : Measure X}
    (hμ : IsStraightMeasure μ)
    (s : Set X) : IsStraightMeasure (μ.restrict s) :=
  hμ.mono Measure.restrict_le_self
def hausdorffPre (r : ℝ≥0∞) : OuterMeasure X :=
  OuterMeasure.mkMetric'.pre (fun s : Set X ↦ Metric.ediam s) r
def lossWeight (n : ℕ) : ℝ≥0∞ :=
  (8 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n
def thinningFraction (n : ℕ) : ℝ≥0 :=
  1 - 2 * (lossWeight n).toNNReal
section Cells
variable [SeparableSpace X] [Nonempty X]
def metricCell (r : ℝ≥0) (n : ℕ) : Set X :=
  ball (denseSeq X n) r \
    ⋃ k : Fin n, ball (denseSeq X k) r
end Cells
def descendingRadius (R : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => min 1 (R 0)
  | n + 1 => min (descendingRadius R n / 2) (R (n + 1))
end Besicovitch


