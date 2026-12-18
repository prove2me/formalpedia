-- Prove2me | Definitions.hex_6e.hex_2a.Def_QuantileDisclosure_Model
-- name    : QuantileDisclosure_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:48.76581+00:00
-- url     : https://prove2.me/theorems/6e2a8cd7-f9b4-549b-912f-8c396b16dc9a
-- title:
--   Bayesian quality-disclosure model, signaling, revenue, and partition policies
-- statement:
--   Qualities and consumer types lie in $[0,1]$. Valuations are nonnegative, affine and weakly increasing in quality, and weakly increasing in type. A signaling scheme is a Markov kernel into a rich standard-Borel signal space together with a measurable regular conditional posterior satisfying Bayes' identity. Revenue optimizes measurable signal-contingent posted prices, and Opt optimizes over all schemes. The module defines disclosure policies, Rqd, generalized quantiles, the comonotone K-quantile policy, and the declared well-defined K-quality policy class.
-- source:
--   Agrawal, Feng, Tang, Simple and Robust Quality Disclosure, arXiv:2602.01066v1, Section 2, pp. 7-10 and Appendix C, p. 40

import Mathlib

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace QuantileDisclosure

/-! The economic model of Agrawal--Feng--Tang, arXiv:2602.01066v1, Section 2.

Signal spaces are represented in the fixed rich standard Borel space `ℝ`.  Finite signal
spaces and the full- and no-information schemes embed in it.  A signaling scheme carries a
regular conditional posterior satisfying Bayes' rectangle identity.  All revenue expectations
are `lintegral`s, so a non-integrable real-valued integrand cannot acquire Lean's default value
zero. -/

/-- Product qualities and consumer types, both in `[0,1]`. -/
abbrev Quality := Set.Icc (0 : ℝ) 1

abbrev Valuation := Quality → Quality → ℝ≥0

def qZero : Quality := ⟨0, by norm_num⟩

def qOne : Quality := ⟨1, by norm_num⟩

/-- Assumption 1, with the paper's "increasing" read as non-decreasing: affine in quality,
non-decreasing in quality and non-decreasing in type. -/
def IsLinearValuation (v : Valuation) : Prop :=
  (∀ θ, ∃ a b : ℝ, ∀ ω, (v θ ω : ℝ) = a * (ω : ℝ) + b) ∧
    (∀ θ, Monotone (v θ)) ∧ (∀ ω, Monotone (fun θ => v θ ω))

/-- A Bayesian signaling scheme for prior `F`: a Markov signal kernel, its signal law, and a
measurable regular conditional posterior.  The last two fields are the marginal and Bayes
identities on every measurable rectangle. -/
structure SignalingScheme (F : ProbabilityMeasure Quality) where
  signal : Kernel Quality ℝ
  signal_markov : IsMarkovKernel signal
  signalLaw : ProbabilityMeasure ℝ
  signalLaw_spec : ∀ D : Set ℝ, MeasurableSet D →
    (signalLaw : Measure ℝ) D = ∫⁻ ω, signal ω D ∂(F : Measure Quality)
  posterior : ℝ → ProbabilityMeasure Quality
  posterior_measurable : Measurable posterior
  bayes_spec : ∀ (B : Set Quality), MeasurableSet B → ∀ (D : Set ℝ), MeasurableSet D →
    ∫⁻ s in D, (posterior s : Measure Quality) B ∂(signalLaw : Measure ℝ) =
      ∫⁻ ω in B, signal ω D ∂(F : Measure Quality)

attribute [instance] SignalingScheme.signal_markov

/-- A measurable nonnegative signal-contingent posted-price rule. -/
structure PricingScheme where
  price : ℝ → ℝ≥0
  measurable_price : Measurable price

/-- Posterior expected valuation of type `θ` after signal `s`. -/
def posteriorValue {F : ProbabilityMeasure Quality} (S : SignalingScheme F)
    (v : Valuation) (θ : Quality) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (v θ ω : ℝ≥0∞) ∂(S.posterior s : Measure Quality)

/-- Revenue at a fixed pricing rule; ties buy. -/
def revenueAtPrice {F : ProbabilityMeasure Quality} (v : Valuation)
    (D : ProbabilityMeasure Quality) (S : SignalingScheme F) (t : PricingScheme) : ℝ≥0∞ :=
  ∫⁻ s, (t.price s : ℝ≥0∞) *
    (D : Measure Quality) {θ | (t.price s : ℝ≥0∞) ≤ posteriorValue S v θ s}
      ∂(S.signalLaw : Measure ℝ)

/-- `Rev(ϕ)`: optimal signal-contingent posted-price revenue. -/
def schemeRevenue {F : ProbabilityMeasure Quality} (v : Valuation)
    (D : ProbabilityMeasure Quality) (S : SignalingScheme F) : ℝ≥0∞ :=
  ⨆ t : PricingScheme, revenueAtPrice v D S t

/-- `Opt`: the supremum over all signaling schemes (on a rich standard Borel signal space). -/
def optimalRevenue (v : Valuation) (F D : ProbabilityMeasure Quality) : ℝ≥0∞ :=
  ⨆ S : SignalingScheme F, schemeRevenue v D S

/-- The full-information experiment reveals the realized quality. -/
def IsFullInformation {F : ProbabilityMeasure Quality} (S : SignalingScheme F) : Prop :=
  ∀ ω, S.signal ω = Measure.dirac (ω : ℝ)

/-- The no-information experiment always sends signal `0`. -/
def IsNoInformation {F : ProbabilityMeasure Quality} (S : SignalingScheme F) : Prop :=
  ∀ ω, S.signal ω = Measure.dirac 0

/-- A disclosure policy maps every Borel prior on `[0,1]` to a signaling scheme for that prior. -/
abbrev DisclosurePolicy := ∀ F : ProbabilityMeasure Quality, SignalingScheme F

/-- The paper's `0 = Q₀ ≤ ⋯ ≤ Q_K = 1`; repeated thresholds (empty bins) are allowed. -/
def IsQuantileProfile (K : ℕ) (Q : Fin (K + 1) → ℝ) : Prop :=
  Q ⟨0, Nat.zero_lt_succ K⟩ = 0 ∧ Q ⟨K, Nat.lt_succ_self K⟩ = 1 ∧ Monotone Q

/-- Right-continuous distribution function `P[X ≤ x]`, used only to define the generalized
inverse.  The paper's displayed CDF itself uses `P[X < x]`. -/
def cdfRight (F : ProbabilityMeasure Quality) (x : ℝ) : ℝ :=
  ((F : Measure Quality) {ω | (ω : ℝ) ≤ x}).toReal

/-- Clamp a real number to the quality interval. -/
def clampQuality (x : ℝ) : Quality :=
  ⟨max 0 (min 1 x), by constructor <;> simp⟩

/-- The generalized inverse `F⁻¹(u) = inf {x ∈ [0,1] | u ≤ P[X ≤ x]}`. -/
def quantile (F : ProbabilityMeasure Quality) (u : Quality) : Quality :=
  clampQuality (sInf {x : ℝ | x ∈ Set.Icc 0 1 ∧ (u : ℝ) ≤ cdfRight F x})

/-- A probability law on `[0,1]` is uniform when every half-open interval has its length. -/
def IsUniform01 (U : ProbabilityMeasure Quality) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    (U : Measure Quality) {u | a < (u : ℝ) ∧ (u : ℝ) ≤ b} = ENNReal.ofReal (b - a)

/-- The unique positive-index bin `(Q_r,Q_{r+1}]` containing `u`; `u=0`, a null event under
the uniform law, is sent to the first bin. -/
def quantileBin {K : ℕ} (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (u : Quality) : Fin K :=
  if h : ∃ r : Fin K,
      Q ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩ < (u : ℝ) ∧
        (u : ℝ) ≤ Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ then
    Classical.choose h
  else ⟨0, hK⟩

def signalCode {K : ℕ} (r : Fin K) : ℝ := r.1 + 1

/-- The comonotone quantile coupling: draw uniform `u`, set `ω=F⁻¹(u)`, and report the
bin of `u`.  This resolves the paper's false uniqueness assertion at atoms. -/
def IsComonotoneQuantileScheme {K : ℕ} (hK : 0 < K) (Q : Fin (K + 1) → ℝ)
    (F : ProbabilityMeasure Quality) (S : SignalingScheme F) : Prop :=
  ∃ U : ProbabilityMeasure Quality, IsUniform01 U ∧
    ∀ (B : Set Quality), MeasurableSet B → ∀ (D : Set ℝ), MeasurableSet D →
      ∫⁻ ω in B, S.signal ω D ∂(F : Measure Quality) =
        (U : Measure Quality)
          {u | quantile F u ∈ B ∧ signalCode (quantileBin hK Q u) ∈ D}

def IsKQuantilePolicy {K : ℕ} (hK : 0 < K) (Q : Fin (K + 1) → ℝ)
    (Φ : DisclosurePolicy) : Prop :=
  IsQuantileProfile K Q ∧ ∀ F, IsComonotoneQuantileScheme hK Q F (Φ F)

def KQuantilePolicies (K : ℕ) (hK : 0 < K) : Set DisclosurePolicy :=
  {Φ | ∃ Q : Fin (K + 1) → ℝ, IsKQuantilePolicy hK Q Φ}

/-- Revenue of a policy on an instance. -/
def policyRevenue (v : Valuation) (F D : ProbabilityMeasure Quality) (Φ : DisclosurePolicy) : ℝ≥0∞ :=
  schemeRevenue v D (Φ F)

/-- Worst-case economic competitive ratio.  `0/0=0` is Lean's convention; the paper's zero
instances do not affect these suprema. -/
def worstCaseRatio (Φ : DisclosurePolicy) : ℝ≥0∞ :=
  ⨆ v : Valuation, ⨆ _hv : IsLinearValuation v,
    ⨆ F : ProbabilityMeasure Quality, ⨆ D : ProbabilityMeasure Quality,
      optimalRevenue v F D / policyRevenue v F D Φ

/-- `Rqd[X]`: infimum of the worst-case ratio over a class of disclosure policies. -/
def rqd (X : Set DisclosurePolicy) : ℝ≥0∞ :=
  ⨅ Φ : X, worstCaseRatio Φ.1

/-- Threshold policies used in Appendix C.  Qualities strictly between consecutive thresholds
are sent to that bin; threshold atoms may be split arbitrarily among the `K` signals. -/
def IsKQualityPolicy {K : ℕ} (_hK : 0 < K) (W : Fin (K + 1) → ℝ)
    (Φ : DisclosurePolicy) : Prop :=
  IsQuantileProfile K W ∧
    (∀ (F : ProbabilityMeasure Quality) (r : Fin K) (ω : Quality),
      W ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩ < (ω : ℝ) →
      (ω : ℝ) < W ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ →
      (Φ F).signal ω {signalCode r} = 1) ∧
    (∀ (F : ProbabilityMeasure Quality) (ω : Quality),
      (Φ F).signal ω (Set.range (signalCode (K := K))) = 1)

def KQualityPolicies (K : ℕ) (hK : 0 < K) : Set DisclosurePolicy :=
  {Φ | ∃ W : Fin (K + 1) → ℝ, IsKQualityPolicy hK W Φ}

end QuantileDisclosure


