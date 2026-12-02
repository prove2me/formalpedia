-- Prove2me | Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
-- name    : AvramDividend_Penalty2015_BandOptimisation
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T07:19:06.141153+00:00
-- url     : https://prove2.me/theorems/0de35a38-b954-5875-88c1-658957b8e61a
-- title:
--   Band optimisation, mixed stopping and HJB regularity
-- statement:
--   Defines the last global band maximisers, the actual policy payoffs, the generator residual transform, the stopping-control value and the mixed reward assumptions. Defines the extended stopping boundaries, the shifted Gerber–Shiu profiles and the endpoint regularity for stochastic HJB uniqueness.
--
--   The mixed payoff counts funded cash through the stopping clock, matching the corrected ruin convention.
--
--   The mixed reward separates the original four conditions from the weaker positive-fee condition derived from the integrated band identity. The positive-fee condition is stated using the shifted Gerber–Shiu profile and the sign of all feasible impulse gains at shift zero.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Sections 6, 7, 9, 10 and 12.

import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical
open scoped _root_.Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Admissible geometric band levels, with distinct endpoints for impulses. -/
def BandLevels (K a l b : ℝ) : Prop :=
  a ≤ l ∧ l ≤ b ∧ (K = 0 → l = b) ∧ (0 < K → l < b)

/-- Global gain maximisers with the largest width, then the largest lower level. -/
def IsLastBand (K a : ℝ) (W F : ℝ → ℝ) (l b : ℝ) : Prop :=
  BandLevels K a l b ∧
  (∀ u v : ℝ, BandLevels K a u v →
    bandGain K W F (u - a) (v - a) ≤ bandGain K W F (l - a) (b - a)) ∧
  (∀ u v : ℝ, BandLevels K a u v →
    bandGain K W F (u - a) (v - a) = bandGain K W F (l - a) (b - a) →
    v - u ≤ b - l ∧ (v - u = b - l → u ≤ l))

/-- Actual expected value of a single band, including the time-zero intervention. -/
noncomputable def actualBandValue (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (w : ℝ → ℝ) (l b x : ℝ) : ℝ :=
  if x < 0 then w x else policyValue L .through q K x w (singleBandDividends L K x l b)

/-- Discounted generator in coordinates relative to the upper band. -/
noncomputable def bandResidual (L : SpectrallyNegativeLevy P 𝓕)
    (q b : ℝ) (v : ℝ → ℝ) (y : ℝ) : ℝ :=
  penaltyGenerator L q b v v (b + y)

/-- Negative Laplace transform of the generator; equation (9.3) via (6.10). -/
noncomputable def residualTransform (L : SpectrallyNegativeLevy P 𝓕)
    (q b : ℝ) (v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(∫ y in Ioi (0 : ℝ), Real.exp (-θ * y) * bandResidual L q b v y)

/-- A gain with a global maximum and monotonicity on either side of it. -/
def UnimodalGain (G : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ b ≥ a, MonotoneOn G (Icc a b) ∧ AntitoneOn G (Ici b)

/-- The mixed stopping/control payoff, including funded net cash through stopping. -/
noncomputable def mixedPolicyValue (L : SpectrallyNegativeLevy P 𝓕)
    (q K x : ℝ) (f : ℝ → ℝ) (D : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) : ℝ :=
  let U := controlledSurplus L x D
  let τ := fun ω => min (T ω) (strictRuin L x D ω)
  ∫ ω, discountedPayoff q U f τ ω + netCashOn q K D (paymentTimes .through (τ ω)) ω ∂P

/-- Supremum over actual stopping times and admissible dividend policies (7.2). -/
noncomputable def mixedValue (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then f x else sSup {r : ℝ | ∃ (D : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞),
    IsPolicy L q K x D ∧ IsStoppingTime 𝓕 T ∧ r = mixedPolicyValue L q K x f D T}

/-- Common regularity and nontrivial stopping condition (7.3)–(7.5). -/
def IsMixedRewardCore (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (f : ℝ → ℝ) : Prop :=
  IsPayoff L.ν 0 f ∧ (∀ x ≥ 0, f x = x + f 0) ∧
  1 ≤ derivWithin f (Iic 0) 0 ∧
  ∃ u > 0, penaltyGenerator L q 0 f f u > 0

/-- The four conditions (7.3)–(7.6) on the mixed reward. -/
def IsMixedReward (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (W f : ℝ → ℝ) : Prop :=
  IsMixedRewardCore L q f ∧
  ∀ c > 0, (∫ y in Ico (0 : ℝ) c,
    penaltyGenerator L q 0 f f (c - y) ∂stieltjesMeasure W) < 0

/-- The weaker positive-fee separation supplied by the integrated identity.
This does not assert the derivative-weighted inequality (7.6). -/
def IsImpulseMixedReward (L : SpectrallyNegativeLevy P 𝓕) (q K : ℝ)
    (W f : ℝ → ℝ) : Prop :=
  IsMixedRewardCore L q f ∧
  (∀ c > 0, f c < gerberFunction L q W f c) ∧
  ∀ l b : ℝ, 0 ≤ l → l < b →
    bandGain K W (gerberFunction L q W f) l b ≤ 0

/-- Shifted Gerber–Shiu transform used in the next continuation band. -/
noncomputable def shiftedGerber (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  gerberFunction L q W (shiftPayoff a f)

/-- Mixed dividend band formula (7.7) and Proposition 7.2. -/
noncomputable def mixedBandProfile (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (W f : ℝ → ℝ) (a l b x : ℝ) : ℝ :=
  bandProfile K W (shiftedGerber L q W f a) (shiftPayoff a f) (l - a) (b - a) (x - a)

/-- Gain of the strategy that waits until exit and then stops (7.8). -/
noncomputable def waitingGain (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f b - shiftedGerber L q W f a (b - a)) / W (b - a)

/-- Mixed waiting profile, which equals the stopping reward outside its interval. -/
noncomputable def waitingProfile (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then shiftedGerber L q W f a (x - a) +
    W (x - a) * waitingGain L q W f a b else f x

/-- Actual value of a band strategy stopped strictly below its lower boundary. -/
noncomputable def actualMixedBand (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (f : ℝ → ℝ) (a l b x : ℝ) : ℝ :=
  if x < a then f x else
    let D := singleBandDividends L K x l b
    mixedPolicyValue L q K x f D (entranceTime (controlledSurplus L x D) (Iio a))

/-- Actual value of waiting until exit from the interval. -/
noncomputable def actualWaiting (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  mixedPolicyValue L q K x f (fun _ _ => 0) (exitTime (surplus L x) (Icc a b))

/-- Extended infimum in (7.9)–(7.10), with infinity when no positive gain exists. -/
noncomputable def mixedAlpha (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (W f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℝ≥0) (_ : ∃ l b : ℝ, BandLevels K (a : ℝ) l b ∧
    0 < bandGain K W (shiftedGerber L q W f a) (l - a) (b - a)), (a : ℝ≥0∞)

/-- Extended infimum for waiting-only strategies (7.13). -/
noncomputable def waitingAlpha (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℝ≥0) (_ : ∃ b > (a : ℝ), 0 < waitingGain L q W f a b), (a : ℝ≥0∞)

/-- The final maximiser in (7.12). -/
def IsLastWaiting (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ (∀ u ≥ a, waitingGain L q W f a u ≤ waitingGain L q W f a b) ∧
  (∀ u ≥ a, waitingGain L q W f a u = waitingGain L q W f a b → u ≤ b)

/-- Regularity condition (12.1): right endpoints of components of the continuation interior. -/
def RightContinuationEndpoint (K : ℝ) (g : ℝ → ℝ) (b : ℝ) : Prop :=
  0 < b ∧ b ∉ interior (noDividendRegion K g) ∧
  ∃ a < b, Ioo a b ⊆ interior (noDividendRegion K g)

/-- Regularity for uniqueness in Section 12. -/
def HJBRegularity (K : ℝ) (g : ℝ → ℝ) : Prop :=
  K = 0 → ∀ b : ℝ, RightContinuationEndpoint K g b →
    ContinuousAt g b ∧ ∃ d : ℝ, HasDerivWithinAt g d (Iic b) b

end AvramDividend.Penalty2015


