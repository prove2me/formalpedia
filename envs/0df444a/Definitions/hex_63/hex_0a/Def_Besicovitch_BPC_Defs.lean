-- Prove2me | Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
-- name    : Besicovitch_BPC_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:05:08.410426+00:00
-- url     : https://prove2.me/theorems/630a84c7-7c3c-5222-b145-abb6e5411acd
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Defs.lean

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Besicovitch
def setEDist {X : Type*} [PseudoEMetricSpace X] (s t : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ s, ⨅ y ∈ t, edist x y
def IsStraightMeasure {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ s, MeasurableSet s → μ s ≤ Metric.ediam s
def BesicovitchPairCondition (E : Type*) [MetricSpace E] [MeasurableSpace E] (β : ℝ) : Prop :=
  ∀ μ : Measure E, IsStraightMeasure μ →
    ∃ τ : ℝ, 0 < τ ∧ ∀ scale : ℝ, 0 < scale →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ e₁ e₂ : Set E,
          MeasurableSet e₁ → MeasurableSet e₂ →
          e₁.Nonempty → e₂.Nonempty → 0 < setEDist e₁ e₂ →
          setEDist e₁ e₂ < ENNReal.ofReal δ →
          (∀ x ∈ e₁ ∪ e₂, ∀ r : ℝ, 0 < r → r < scale →
            ENNReal.ofReal (2 * β * r) < μ (Metric.ball x r)) →
          ∃ v : Set E,
            IsOpen v ∧ (v ∩ e₁).Nonempty ∧ (v ∩ e₂).Nonempty ∧
            ENNReal.ofReal τ * Metric.ediam v < μ (v \ (e₁ ∪ e₂))
end Besicovitch


