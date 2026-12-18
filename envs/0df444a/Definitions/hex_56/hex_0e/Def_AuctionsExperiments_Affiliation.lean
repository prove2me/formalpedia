-- Prove2me | Definitions.hex_56.hex_0e.Def_AuctionsExperiments_Affiliation
-- name    : AuctionsExperiments_Affiliation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:42.170473+00:00
-- url     : https://prove2.me/theorems/560e8afa-d317-56dd-a26c-8434eed24293
-- title:
--   Affiliation (MTP₂) of a random vector; conditional measures (Sections 5.2-5.3, Appendix A.10)
-- statement:
--   A function $q$ on $\mathbb R^\iota$ is **MTP₂** if $q(z)q(z')\le q(z\vee z')q(z\wedge z')$ for all $z,z'$ (coordinatewise max and min). A random vector in $\mathbb R^k$ with law $\mu$ is **affiliated** if $\mu$ has an MTP₂ density with respect to a product of σ-finite measures on the coordinates. For a joint density $g(\theta,x)$ with respect to $d\theta\otimes\nu$, the conditional measure of $x$ given $\theta$ is $\mu_\theta=\nu.\mathrm{withDensity}(g(\theta,\cdot))\,/\int g(\theta,x)\,d\nu(x)$.
-- source:
--   arXiv:2609.21168v1, Section 5.2, p. 26; Appendix A.10.1, p. 38

import Mathlib

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace AuctionsExperiments

/-! Affiliation (Milgrom and Weber 1982), as used in Sections 5.2-5.3 and Appendix A.10-A.11 of
arXiv:2609.21168v1. -/

/-- A function on `ℝ^ι` is MTP₂ (log-supermodular): `q(z) q(z') ≤ q(z ∨ z') q(z ∧ z')`. -/
def IsMTP2 {ι : Type*} (q : (ι → ℝ) → ℝ≥0∞) : Prop :=
  ∀ z z' : ι → ℝ, q z * q z' ≤ q (z ⊔ z') * q (z ⊓ z')

/-- A random vector in `ℝ^k` with law `μ` is affiliated: `μ` has a density with respect to a
product of σ-finite measures on the coordinates, and that density is MTP₂. -/
def Affiliated {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∃ ν : Fin k → Measure ℝ, (∀ i, SigmaFinite (ν i)) ∧
    ∃ q : (Fin k → ℝ) → ℝ≥0∞, Measurable q ∧ μ = (Measure.pi ν).withDensity q ∧ IsMTP2 q

/-- The conditional law `μ_θ` of `x` given `θ` when `(θ, x)` has the joint density `g(θ, x)` with
respect to `dθ ⊗ ν`: `μ_θ = ν.withDensity (g θ) / ∫ g(θ, x) dν(x)` (Lemma A.3, p. 38). -/
def condMeasure {X : Type*} [MeasurableSpace X] (ν : Measure X) (g : ℝ → X → ℝ≥0∞) (θ : ℝ) :
    Measure X :=
  (∫⁻ x, g θ x ∂ν)⁻¹ • ν.withDensity (g θ)

end AuctionsExperiments


