-- Prove2me | Definitions.hex_7d.hex_96.Def_SocialLearningInefficiency_Main_Model
-- name    : SocialLearningInefficiency_Main_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:14.313762+00:00
-- url     : https://prove2.me/theorems/7d963d38-c04a-5fcc-bc33-0f0b8d7dc3d7
-- title:
--   Binary social-learning environment and Bayes-consistent private beliefs
-- statement:
--   The binary model uses high/low states and actions, a uniform prior represented by the equal mixture of two state-conditional probability laws, and an infinite conditionally i.i.d. sequence of private posterior beliefs. The conditional CDFs are derived from those laws; continuity and the Bayes identities (A.1) are explicit predicates.
-- source:
--   arXiv:2602.08812v2, Standing assumptions (§2.1), p. 6 (PDF p. 6)

import Mathlib

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SocialLearningInefficiency.Main

/-- The paper's binary state and action spaces. `true` is `h` and `false` is `ℓ`.
Lean time `n : ℕ` represents source time `t = n + 1`. -/
abbrev BinaryState := Bool

abbrev BinaryAction := Bool

/-- Finite-dimensional factorization of a conditionally i.i.d. private-belief sequence. -/
def ConditionallyIID {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (X n)) ∧
  (∀ n x, μ {ω | X n ω ≤ x} = μ {ω | X 0 ω ≤ x}) ∧
  ∀ (s : Finset ℕ) (A : ℕ → Set ℝ),
    (∀ i ∈ s, MeasurableSet (A i)) →
      μ (⋂ i ∈ s, X i ⁻¹' A i) = ∏ i ∈ s, μ (X i ⁻¹' A i)

/-- The binary-state private-signal environment on a common trajectory space.
`highLaw` and `lowLaw` are the laws conditional on the two states; their equal mixture is
the source's uniform prior. -/
structure Model (Ω : Type*) [MeasurableSpace Ω] where
  highLaw : Measure Ω
  lowLaw : Measure Ω
  high_probability : IsProbabilityMeasure highLaw
  low_probability : IsProbabilityMeasure lowLaw
  privateBelief : ℕ → Ω → ℝ
  iid_high : ConditionallyIID highLaw privateBelief
  iid_low : ConditionallyIID lowLaw privateBelief
  privateBelief_high_range : ∀ n, ∀ᵐ ω ∂highLaw, privateBelief n ω ∈ Set.Icc (0 : ℝ) 1
  privateBelief_low_range : ∀ n, ∀ᵐ ω ∂lowLaw, privateBelief n ω ∈ Set.Icc (0 : ℝ) 1

attribute [instance] Model.high_probability Model.low_probability

/-- The unconditional law under the uniform prior. -/
def priorLaw {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) : Measure Ω :=
  ((2 : ℝ≥0∞)⁻¹) • (m.highLaw + m.lowLaw)

/-- The conditional CDF `F_h`. -/
def highCDF {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (q : ℝ) : ℝ :=
  (m.highLaw {ω | m.privateBelief 0 ω ≤ q}).toReal

/-- The conditional CDF `F_ℓ`. -/
def lowCDF {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (q : ℝ) : ℝ :=
  (m.lowLaw {ω | m.privateBelief 0 ω ≤ q}).toReal

/-- The unconditional CDF `F = (F_h + F_ℓ)/2`. -/
def unconditionalCDF {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (q : ℝ) : ℝ :=
  (highCDF m q + lowCDF m q) / 2

/-- The paper's continuity assumption on the two conditional CDFs. -/
def ContinuousPrivateCDFs {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) : Prop :=
  Continuous (highCDF m) ∧ Continuous (lowCDF m)

/-- Bayes consistency of private posterior beliefs, in the equivalent CDF identities (A.1).
These identities prevent `F`, `F_h`, and `F_ℓ` from being three unrelated CDFs. -/
def BayesConsistentPrivateBeliefs {Ω : Type*} [MeasurableSpace Ω]
    (m : Model Ω) : Prop :=
  IntervalIntegrable (unconditionalCDF m) volume 0 1 ∧
    ∀ q ∈ Set.Icc (0 : ℝ) 1,
      highCDF m q =
          2 * (q * unconditionalCDF m q - ∫ x in (0 : ℝ)..q, unconditionalCDF m x) ∧
        lowCDF m q =
          2 * ((1 - q) * unconditionalCDF m q + ∫ x in (0 : ℝ)..q, unconditionalCDF m x)

end SocialLearningInefficiency.Main


