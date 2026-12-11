-- Prove2me | Definitions.hex_1b.hex_35.Def_P1_03_kappaSet
-- name    : P1_03_kappaSet
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:37:52.283303+00:00
-- url     : https://prove2.me/theorems/1b35e4c3-b2b9-50a4-a695-e2fe52a8fba5
-- title:
--   kappaSet

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly
import Definitions.hex_c3.hex_f3.Def_P1_03_mnorm2
import Definitions.hex_f3.hex_4a.Def_P1_03_chi

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- The set in Definition 2.12 for given `ε` and `δ`: the values
`χ((α₀,β₀),(α₀+Δα₀,β₀+Δβ₀))/ε` over all `ΔB_i` with `‖ΔB_i‖₂ ≤ ε ω_i` and all `Δα₀`, `Δβ₀`, `Δx`
satisfying the constraint of Definition 2.12, with `x+Δx ≠ 0`, `[α₀+Δα₀, β₀+Δβ₀]^T ≠ 0`, and
`(α₀+Δα₀, β₀+Δβ₀)` within chordal distance `δ` of `(α₀,β₀)`. Values in `ℝ≥0∞`, so that the
supremum is always defined. -/
noncomputable def kappaSet (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (ω : Fin (k + 1) → ℝ)
    (α₀ β₀ : ℂ) (x : Fin n → ℂ) (ε δ : ℝ) : Set ℝ≥0∞ :=
  { r | ∃ (ΔB : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (Δα₀ Δβ₀ : ℂ) (Δx : Fin n → ℂ),
      (∀ i, mnorm2 (ΔB i) ≤ ε * ω i) ∧
      (homPoly B (α₀ + Δα₀) (β₀ + Δβ₀) + homPoly ΔB (α₀ + Δα₀) (β₀ + Δβ₀)) *ᵥ (x + Δx) = 0 ∧
      x + Δx ≠ 0 ∧ ![α₀ + Δα₀, β₀ + Δβ₀] ≠ 0 ∧
      chi ![α₀, β₀] ![α₀ + Δα₀, β₀ + Δβ₀] ≤ δ ∧
      r = ENNReal.ofReal (chi ![α₀, β₀] ![α₀ + Δα₀, β₀ + Δβ₀] / ε) }
end P103


