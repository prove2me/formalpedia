-- Prove2me | Definitions.hex_a0.hex_50.Def_AvramDividend_Penalty2015_RecursiveBands
-- name    : AvramDividend_Penalty2015_RecursiveBands
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T07:24:51.639884+00:00
-- url     : https://prove2.me/theorems/a0506537-6aa2-5e6e-affc-a279dd086b89
-- title:
--   Recursive multi-band strategies and associated policies
-- statement:
--   Defines the multi-band schedule indexed by run and iteration, its actual dividend feedback, finite prefixes, and the recursive update and restart using mixed stopping profiles. Defines the associated-policy feedback and the exponential-claims Lévy model.
--
--   The zero-fee associated policy may hold zero reserves even when the continuation region is empty.
--
--   A completed infinite run with finite upper-boundary limit also defines an action boundary. Zero-fee reflection there and the fee-saturating payout target in the limiting profile are included in the policy. The existence of the latter target is a mathematical obligation of the recursion, not an assumed optimality condition. The band width covers the positive fee.
--
--   A zero-fee lump-sum intervention of the associated policy is required to saturate the candidate intervention equality, as used in the proof of Lemma 12.4.
--
--   The index is now a well-founded subset of nonnegative reserve levels. Every finite limit of an initial segment can itself be an action boundary and can be followed by a new stage, including limits of earlier restart levels. The separation hypothesis refers only to analytically generated prefixes and their residuals; it does not use the optimal value.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Sections 11–13.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical
open scoped _root_.Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A band and the value profile constructed at that stage. -/
structure BandStage where
  start : ℝ
  lower : ℝ
  upper : ℝ
  profile : ℝ → ℝ

/-- Active bands indexed by their actual starting reserves.
A well-founded increasing order permits arbitrary countable limit stages. -/
structure BandRecursion where
  active : Set ℝ
  stage : ℝ → BandStage

/-- An initial segment, including one with no greatest member. -/
def IsBandPrefix (R : BandRecursion) (A : Set ℝ) : Prop :=
  A.Nonempty ∧ A ⊆ R.active ∧
  ∀ i ∈ A, ∀ j ∈ R.active, j < i → j ∈ A

/-- Initial segment through the specified stage. -/
def prefixBands (R : BandRecursion) (i : ℝ) : BandRecursion :=
  ⟨R.active ∩ Iic i, R.stage⟩

/-- Earlier stages of a particular band. -/
def earlierBands (R : BandRecursion) (i : ℝ) : Set ℝ :=
  R.active ∩ Iio i

/-- A successor stage is the least active index strictly above its predecessor. -/
def IsNextIndex (R : BandRecursion) (i j : ℝ) : Prop :=
  i ∈ R.active ∧ IsLeast (R.active ∩ Ioi i) j

/-- The supremum of the value profiles of a nonempty prefix. -/
noncomputable def prefixProfile (R : BandRecursion) (A : Set ℝ) (x : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ i ∈ A, v = (R.stage i).profile x}

/-- A finite limit of an initial segment that has no final stage. -/
def IsBandLimit (R : BandRecursion) (A : Set ℝ) (γ : ℝ) : Prop :=
  IsBandPrefix R A ∧ (¬ ∃ i, IsGreatest A i) ∧
  IsLUB ((fun i => (R.stage i).upper) '' A) γ

/-- The reserve just after a claim and before a dividend payment. -/
noncomputable def preDividendReserve (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  surplus L x t ω - leftDividend D t ω

/-- Dividend action interval after a band and before its successors. -/
def InDividendRegion (R : BandRecursion) (i y : ℝ) : Prop :=
  i ∈ R.active ∧ (R.stage i).upper ≤ y ∧
  ∀ j ∈ R.active, i < j → y < (R.stage j).start

/-- Geometrically interlaced stages, ordered by their starting reserves. -/
def OrderedBands (K : ℝ) (R : BandRecursion) : Prop :=
  0 ∈ R.active ∧ WellFounded (fun i j : R.active => i.1 < j.1) ∧
  (∀ i ∈ R.active, (R.stage i).start = i ∧ 0 ≤ i ∧
    i ≤ (R.stage i).upper ∧ 0 ≤ (R.stage i).lower ∧
    (R.stage i).lower ≤ (R.stage i).upper ∧
    (K = 0 → (R.stage i).lower = (R.stage i).upper) ∧
    (0 < K → (R.stage i).lower < (R.stage i).upper ∧
      K ≤ (R.stage i).upper - (R.stage i).lower)) ∧
  ∀ i ∈ R.active, ∀ j ∈ R.active, i < j →
    (R.stage i).upper < j

/-- The maximum reserve reduction that saturates the intervention inequality. -/
noncomputable def saturatedPayment (K : ℝ) (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup (insert 0 {u : ℝ | 0 ≤ u ∧ u ≤ v ∧ g v - g (v - u) + K = u})

/-- An action interval after the finite limit of any initial segment. -/
def InLimitDividendRegion (R : BandRecursion) (A : Set ℝ) (γ y : ℝ) : Prop :=
  IsBandLimit R A γ ∧ γ ≤ y ∧
  ∀ i ∈ R.active, i ∉ A → y < i

/-- Reflection at a finite limit, or the least fee-saturating reserve target. -/
noncomputable def limitPayoutTarget (K : ℝ) (R : BandRecursion) (A : Set ℝ)
    (γ : ℝ) : ℝ :=
  if K = 0 then γ else γ - saturatedPayment K (prefixProfile R A) γ

/-- The feedback strategy of Definition 11.1.
Continuous dividends are carried by upper reflection boundaries; impulses
reduce available reserves to the designated target. -/
def IsMultiBandPolicy (L : SpectrallyNegativeLevy P 𝓕)
    (q K x : ℝ) (R : BandRecursion) (D : ℝ≥0 → Ω → ℝ) : Prop :=
  OrderedBands K R ∧ IsPolicy L q K x D ∧
  (∀ ω (t : ℝ≥0), (t : ℝ≥0∞) ≤ strictRuin L x D ω →
    (∀ i : ℝ, InDividendRegion R i (preDividendReserve L x D t ω) →
      dividendJump D t ω = preDividendReserve L x D t ω - (R.stage i).lower) ∧
    (∀ (A : Set ℝ) (γ : ℝ),
      InLimitDividendRegion R A γ (preDividendReserve L x D t ω) →
      dividendJump D t ω = preDividendReserve L x D t ω - limitPayoutTarget K R A γ) ∧
    ((¬ ∃ i : ℝ, InDividendRegion R i (preDividendReserve L x D t ω)) →
      (¬ ∃ (A : Set ℝ) (γ : ℝ), InLimitDividendRegion R A γ (preDividendReserve L x D t ω)) →
      dividendJump D t ω = 0)) ∧
  (K = 0 → ∀ ω,
    regulatorMeasure (continuousDividend D) ω
      {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ strictRuin L x D ω ∧
        (¬ ∃ i ∈ R.active, controlledSurplus L x D s.toNNReal ω = (R.stage i).upper) ∧
        (¬ ∃ (A : Set ℝ) (γ : ℝ), IsBandLimit R A γ ∧
          controlledSurplus L x D s.toNNReal ω = γ)} = 0)

/-- Update from an existing profile at the last upper boundary by (7.9)–(7.13).
In the waiting branch, the payout target is the least previous reserve that
realises the intervention equality. -/
def IsNextStage (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (W : ℝ → ℝ) (b : ℝ) (v : ℝ → ℝ) (S : BandStage) : Prop :=
  let f := shiftPayoff b v
  let A := mixedAlpha L q K W f
  let B := waitingAlpha L q W f
  ¬ CompletelyMonotoneAbove (phi L q) (residualTransform L q b v) ∧
  ((K = 0 ∨ (0 < K ∧ A ≤ B)) ∧ A < ⊤ ∧
    ∃ l u : ℝ, IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l u ∧
      S.start = b + A.toReal ∧ S.lower = b + l ∧ S.upper = b + u ∧
      S.profile = fun x => if x ≤ b then v x else
        mixedBandProfile L q K W f A.toReal l u (x - b)) ∨
  (¬ CompletelyMonotoneAbove (phi L q) (residualTransform L q b v) ∧
    0 < K ∧ B < A ∧ B < ⊤ ∧ ∃ u : ℝ,
      IsLastWaiting L q W f B.toReal u ∧
      S.start = b + B.toReal ∧ S.upper = b + u ∧
      IsLeast {l : ℝ | 0 ≤ l ∧ l ≤ b ∧
        f u - v l = b + u - l - K} S.lower ∧
      S.profile = fun x => if x ≤ b then v x else
        waitingProfile L q W f B.toReal u (x - b))

/-- The local recursion equations, allowing a prefix to stop before extension.
Every noninitial stage is generated from its immediate predecessor or its finite limit. -/
def IsRecursivePrefix (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (W w : ℝ → ℝ) (R : BandRecursion) : Prop :=
  OrderedBands K R ∧
  IsLastBand K 0 W (gerberFunction L q W w) (R.stage 0).lower (R.stage 0).upper ∧
  (R.stage 0).profile = bandProfile K W (gerberFunction L q W w) w
    (R.stage 0).lower (R.stage 0).upper ∧
  ∀ i ∈ R.active, i ≠ 0 →
    (∃ j, IsNextIndex R j i ∧
      IsNextStage L q K W (R.stage j).upper (R.stage j).profile (R.stage i)) ∨
    (∃ γ, IsBandLimit R (earlierBands R i) γ ∧
      IsNextStage L q K W γ (prefixProfile R (earlierBands R i)) (R.stage i))

/-- A completed recursion extends every unfinished successor or finite-limit prefix.
Completeness is the explicit analytical termination rule, not an optimality assumption. -/
def IsRecursiveBands (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (W w : ℝ → ℝ) (R : BandRecursion) : Prop :=
  IsRecursivePrefix L q K W w R ∧
  (∀ i ∈ R.active,
    let S := R.stage i
    (CompletelyMonotoneAbove (phi L q) (residualTransform L q S.upper S.profile) →
      ∀ j ∈ R.active, j ≤ i) ∧
    (¬ CompletelyMonotoneAbove (phi L q) (residualTransform L q S.upper S.profile) →
      ∃ j, IsNextIndex R i j ∧ IsNextStage L q K W S.upper S.profile (R.stage j))) ∧
  ∀ (A : Set ℝ) (γ : ℝ), IsBandLimit R A γ →
    let v := prefixProfile R A
    (CompletelyMonotoneAbove (phi L q) (residualTransform L q γ v) → A = R.active) ∧
    (¬ CompletelyMonotoneAbove (phi L q) (residualTransform L q γ v) →
      ∃ j, IsLeast (R.active \ A) j ∧ IsNextStage L q K W γ v (R.stage j))

/-- The limiting profile of the completed recursion. -/
noncomputable def recursiveProfile (R : BandRecursion) (x : ℝ) : ℝ :=
  prefixProfile R R.active x

/-- The unresolved positive-fee separation assumption for the source algorithm.
It concerns analytically generated prefixes only, with no reference to optimal values.
Every failed test must produce a reward satisfying the original mixed-reward conditions. -/
def HasRecursiveSeparation (L : SpectrallyNegativeLevy P 𝓕)
    (q K : ℝ) (W w : ℝ → ℝ) : Prop :=
  ∀ R : BandRecursion, IsRecursivePrefix L q K W w R →
    (∀ i ∈ R.active,
      let S := R.stage i
      ¬ CompletelyMonotoneAbove (phi L q) (residualTransform L q S.upper S.profile) →
      IsMixedReward L q W (shiftPayoff S.upper S.profile)) ∧
    ∀ (A : Set ℝ) (γ : ℝ), IsBandLimit R A γ →
      let v := prefixProfile R A
      ¬ CompletelyMonotoneAbove (phi L q) (residualTransform L q γ v) →
      IsMixedReward L q W (shiftPayoff γ v)

/-- The policy associated with a candidate under Definition 12.2. -/
def IsAssociatedPolicy (L : SpectrallyNegativeLevy P 𝓕)
    (q K x : ℝ) (g : ℝ → ℝ) (D : ℝ≥0 → Ω → ℝ) : Prop :=
  IsPolicy L q K x D ∧
  (K = 0 →
    (∀ ω (t : ℝ≥0), (t : ℝ≥0∞) ≤ strictRuin L x D ω →
      0 < dividendJump D t ω →
      g (preDividendReserve L x D t ω) -
        g (controlledSurplus L x D t ω) = dividendJump D t ω) ∧
    (∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < strictRuin L x D ω →
      controlledSurplus L x D t ω ∈ closure (noDividendRegion K g) ∪ {0}) ∧
    ∀ ω, regulatorMeasure D ω
      {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ strictRuin L x D ω ∧
        preDividendReserve L x D s.toNNReal ω ∉
          closure (Ici 0 \ noDividendRegion K g)} = 0) ∧
  (0 < K → ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) ≤ strictRuin L x D ω →
    dividendJump D t ω =
      if preDividendReserve L x D t ω ∈ Ici 0 \ noDividendRegion K g
      then saturatedPayment K g (preDividendReserve L x D t ω) else 0)

/-- Exponential claim Lévy measure with drift p and intensity lam. -/
def ExponentialClaims (L : SpectrallyNegativeLevy P 𝓕) (p lam μ : ℝ) : Prop :=
  0 < p ∧ 0 < lam ∧ 0 < μ ∧ lam < p * μ ∧ L.σ = 0 ∧
  L.ν = volume.withDensity (fun z => if z < 0 then
    ENNReal.ofReal (lam * μ * Real.exp (μ * z)) else 0) ∧
  (∀ s ≥ 0, L.ψ s = p * s - lam * s / (μ + s))

/-- Negative derivative numerator of the reflection gain, up to its positive denominator. -/
noncomputable def reflectionStationary (W F : ℝ → ℝ) (b : ℝ) : ℝ :=
  (1 - deriv F b) * iteratedDeriv 2 W b + iteratedDeriv 2 F b * deriv W b

end AvramDividend.Penalty2015


