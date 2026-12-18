-- Prove2me | Definitions.hex_24.hex_7e.Def_QuantileDisclosure_Cmrs
-- name    : QuantileDisclosure_Cmrs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:47.592893+00:00
-- url     : https://prove2.me/theorems/247eb65e-21b7-53d3-9867-a88f1ff4dfc4
-- title:
--   CMRS and single-crossing valuations, posterior revenue, and Myer revenue
-- statement:
--   Defines the declared cross-multiplied reading of CMRS, strict increasing differences, separable representations, posterior posted-price revenue, and the monopoly revenue of a transformed type.
-- source:
--   Agrawal, Feng, Tang, arXiv:2602.01066v1, Assumptions 2-3 and Definition A.1, pp. 32-34

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace QuantileDisclosure

/-- Real extension of a type section of a valuation. -/
def typeSection (v : Valuation) (ω : Quality) (x : ℝ) : ℝ :=
  (v (clampQuality x) ω : ℝ)

def typeDeriv (v : Valuation) (θ ω : Quality) : ℝ :=
  derivWithin (typeSection v ω) (Set.Icc 0 1) (θ : ℝ)

/-- Declared reading of Assumption 2: cross multiplication of the derivative ratios, including
the zero-derivative cases, with a nonzero quality factor. -/
def IsCMRS (v : Valuation) : Prop :=
  (∀ θ, Monotone (v θ)) ∧ (∀ ω, Monotone (fun θ => v θ ω)) ∧
    (∀ ω, DifferentiableOn ℝ (typeSection v ω) (Set.Icc 0 1)) ∧
    ∃ τ : Quality → ℝ, (∃ ω, τ ω ≠ 0) ∧
      ∀ θ ω₁ ω₂, typeDeriv v θ ω₁ * τ ω₂ = typeDeriv v θ ω₂ * τ ω₁

/-- Assumption 3: increasing (strictly) in quality, non-decreasing in type, and strict
increasing differences. -/
def IsSingleCrossing (v : Valuation) : Prop :=
  (∀ θ, StrictMono (v θ)) ∧ (∀ ω, Monotone (fun θ => v θ ω)) ∧
    ∀ θ₁ θ₂ ω₁ ω₂ : Quality, (θ₂ : ℝ) < θ₁ → (ω₂ : ℝ) < ω₁ →
      (v θ₂ ω₁ : ℝ) - v θ₂ ω₂ < (v θ₁ ω₁ : ℝ) - v θ₁ ω₂

/-- The separable representation of Lemma A.3. -/
def IsSeparableRepresentation (v : Valuation) (a b : Quality → ℝ) (u : Quality → ℝ) : Prop :=
  (∀ ω, 0 ≤ a ω) ∧ (∀ ω, 0 ≤ b ω) ∧ (∀ θ, 0 ≤ u θ) ∧
    Monotone u ∧ u qZero = 0 ∧
    ∀ θ ω, (v θ ω : ℝ) = a ω + b ω * u θ

/-- Definition A.1: posted-price revenue as a function of a posterior law. -/
def posteriorPostedRevenue (v : Valuation) (D : ProbabilityMeasure Quality)
    (μ : ProbabilityMeasure Quality) : ℝ≥0∞ :=
  ⨆ p : ℝ≥0, (p : ℝ≥0∞) * (D : Measure Quality)
    {θ | (p : ℝ≥0∞) ≤ ∫⁻ ω, (v θ ω : ℝ≥0∞) ∂(μ : Measure Quality)}

/-- Monopoly revenue of the transformed type `u(θ)`, the repair required in Lemma A.5. -/
def myerRevenue (u : Quality → ℝ) (D : ProbabilityMeasure Quality) : ℝ≥0∞ :=
  ⨆ z : ℝ≥0, (z : ℝ≥0∞) * (D : Measure Quality) {θ | (z : ℝ) ≤ u θ}

/-- The printed `Myer(D)` for the identity type. -/
def Myer (D : ProbabilityMeasure Quality) : ℝ≥0∞ :=
  myerRevenue (fun θ => (θ : ℝ)) D

end QuantileDisclosure


