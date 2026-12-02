-- Prove2me | Definitions.hex_7a.hex_8c.Def_AvramDividend_Penalty2015_LocalVerification
-- name    : AvramDividend_Penalty2015_LocalVerification
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-01T19:07:57.386811+00:00
-- url     : https://prove2.me/theorems/7a8cbe73-8e4c-55a2-8ae2-fe280898b737
-- title:
--   Local stochastic supersolutions and pasting clocks
-- statement:
--   Define the boundary and growth requirements for HJB candidates, the stopped supersolution on a closed interval, finite partitions by closed intervals, and the successive entrance and exit clocks used to paste adjoining intervals.
--
--   A zero-fee supersolution on an interval containing zero also dominates the actual zero-reflection payoff at zero. This is a boundary-action condition, independent of the unknown optimal value.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Definition 4.1(i) and Section 8.

import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu
import Mathlib.MeasureTheory.Function.UniformIntegrable

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical
open scoped _root_.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A real function with right-continuity and left limits at every point. -/
def Cadlag (g : ℝ → ℝ) : Prop :=
  (∀ x, ContinuousWithinAt g (Ici x) x) ∧
  ∀ x, ∃ l, Tendsto g (𝓝[<] x) (𝓝 l)

/-- The admissible HJB boundary values and growth in Definition 4.1. -/
def IsHJBCandidate (L : SpectrallyNegativeLevy P 𝓕) (w g : ℝ → ℝ) : Prop :=
  Cadlag g ∧ (∀ x, x < 0 → g x = w x) ∧
    (¬ L.BoundedVariation → g 0 = w 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 0, |g x| ≤ C * (1 + x)

/-- The finite-difference intervention-gradient bound on a region. -/
def GradientBound (K : ℝ) (g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y : ℝ, 0 < y → y < x → y - K ≤ g x - g (x - y)

/-- The first exit time from an interval. -/
noncomputable def exitTime (X : ℝ≥0 → Ω → ℝ) (I : Set ℝ) (ω : Ω) : ℝ≥0∞ :=
  entranceTime X Iᶜ ω

/-- The stopped discounted candidate for the uncontrolled surplus on I. -/
noncomputable def localProcess (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (g : ℝ → ℝ) (I : Set ℝ) : ℝ≥0 → Ω → ℝ :=
  stoppedPayoff q (surplus L x) g (exitTime (surplus L x) I)

/-- Actual expected payoff of immediate reflection at zero, with zero fee. -/
noncomputable def zeroBarrierValue (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (w : ℝ → ℝ) : ℝ :=
  let X := surplus L 0
  let D := upperRegulator X 0
  let U := fun t ω => X t ω - D t ω
  let τ := entranceTime U (Iio 0)
  ∫ ω, discountedPayoff q U w τ ω + stoppedRegulator q D τ ω ∂P

/-- The local stochastic supersolution condition of Definition 4.1(i). -/
def IsLocalSupersolution (L : SpectrallyNegativeLevy P 𝓕) (q K : ℝ)
    (w g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsHJBCandidate L w g ∧ IsClosed I ∧ OrdConnected I ∧ I ⊆ Ici 0 ∧
    GradientBound K g I ∧
    (K = 0 → (0 : ℝ) ∈ I → zeroBarrierValue L q w ≤ g 0) ∧
    ∀ x ∈ I, Supermartingale (localProcess L q x g I) 𝓕 P ∧
      UniformIntegrable (localProcess L q x g I) 1 P

/-- A partition by finitely many closed intervals with disjoint interiors. -/
def IsIntervalPartition {n : ℕ} (I : Fin n → Set ℝ) : Prop :=
  (∀ i, IsClosed (I i) ∧ OrdConnected (I i)) ∧
    (⋃ i, I i) = Ici 0 ∧
    ∀ i j, i ≠ j → Disjoint (interior (I i)) (interior (I j))

/-- First entrance at or after a specified extended time. -/
noncomputable def entranceAfter (X : ℝ≥0 → Ω → ℝ) (A : Set ℝ)
    (start : ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : start ≤ (t : ℝ≥0∞) ∧ X t ω ∈ A), (t : ℝ≥0∞)

/-- Successive inner entrances and outer exits around the joint boundary. -/
noncomputable def bandPassages (X : ℝ≥0 → Ω → ℝ) (a ε : ℝ) (ω : Ω) :
    ℕ → ℝ≥0∞ × ℝ≥0∞
  | 0 =>
    let enter := entranceAfter X (Icc (a - ε) (a + ε)) 0 ω
    (enter, entranceAfter X (Icc (a - 2 * ε) (a + 2 * ε))ᶜ enter ω)
  | n + 1 =>
    let enter := entranceAfter X (Icc (a - ε) (a + ε)) (bandPassages X a ε ω n).2 ω
    (enter, entranceAfter X (Icc (a - 2 * ε) (a + 2 * ε))ᶜ enter ω)

/-- Sum the increments of the stopped process during visits to the boundary band. -/
noncomputable def insideBandIncrements (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (g : ℝ → ℝ) (a ε : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' n : ℕ,
    let clocks := bandPassages (surplus L x) a ε ω n
    let S := localProcess L q x g (Ici 0)
    S (min (t : ℝ≥0∞) clocks.2).toNNReal ω - S (min (t : ℝ≥0∞) clocks.1).toNNReal ω

end AvramDividend.Penalty2015


