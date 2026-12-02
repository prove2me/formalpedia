-- Prove2me | Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
-- name    : Besicovitch_Measure_UniformDensity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:05:51.986152+00:00
-- url     : https://prove2.me/theorems/708fb3c5-9d2c-4ef8-919d-e607683b2f08
-- title:
--   Uniform Density
-- statement:
--   Definitions and structural lemmas for Uniform Density, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensity.lean

module
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Mathlib.MeasureTheory.Measure.Prod
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
namespace Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
def uniformDensitySet (mu : Measure X)
    (A : Set X) (γ : ℝ) (m : ℕ) : Set X :=
  {x ∈ A | ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / (m + 1 : ℝ) →
    ENNReal.ofReal (2 * γ * (q : ℝ)) ≤ mu (Metric.ball x q)}
end Besicovitch


