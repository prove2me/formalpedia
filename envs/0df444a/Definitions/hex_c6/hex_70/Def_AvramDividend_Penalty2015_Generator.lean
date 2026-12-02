-- Prove2me | Definitions.hex_c6.hex_70.Def_AvramDividend_Penalty2015_Generator
-- name    : AvramDividend_Penalty2015_Generator
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-01T19:07:12.4012+00:00
-- url     : https://prove2.me/theorems/c670f407-72ca-5001-b168-e482bba0f96a
-- title:
--   Payoff classes and the penalty-modified generator
-- statement:
--   Define the payoff and penalty classes, discounted stopping, and the generator with a prescribed payoff below the stopping boundary. The Lévy measure uses signed negative jump sizes.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Definitions 2.1 and equations (3.9)–(3.11).

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Martingale.Basic

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The standing assumptions on the uncontrolled surplus and its filtration. -/
def RiskAssumptions (L : SpectrallyNegativeLevy P 𝓕) : Prop :=
  ¬ L.HasMonotonePaths ∧ Integrable (L.X 1) P ∧
    (0 < ∫ ω, L.X 1 ω ∂P) ∧
    (∀ t : ℝ≥0, 𝓕 t = ⨅ s : Ioi t, 𝓕 s.1) ∧
    (∀ (t : ℝ≥0) (s n : Set Ω), s ⊆ n → MeasurableSet n → P n = 0 →
      @MeasurableSet Ω (𝓕 t) s)

/-- The uncontrolled surplus started at reserve x. -/
def surplus (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => x + L.X t ω

/-- First entrance into an open set, with infinity when there is no entrance. -/
noncomputable def entranceTime (X : ℝ≥0 → Ω → ℝ) (A : Set ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : X t ω ∈ A), (t : ℝ≥0∞)

/-- Terminal discounted payoff. The payoff at infinite time is zero. -/
noncomputable def discountedPayoff (q : ℝ) (X : ℝ≥0 → Ω → ℝ) (w : ℝ → ℝ)
    (τ : Ω → ℝ≥0∞) (ω : Ω) : ℝ :=
  if τ ω = ⊤ then 0 else Real.exp (-q * (τ ω).toReal) * w (X (τ ω).toNNReal ω)

/-- Discounted payoff stopped by the calendar time t. -/
noncomputable def stoppedPayoff (q : ℝ) (X : ℝ≥0 → Ω → ℝ) (w : ℝ → ℝ)
    (τ : Ω → ℝ≥0∞) (t : ℝ≥0) : Ω → ℝ :=
  discountedPayoff q X w fun ω => min (t : ℝ≥0∞) (τ ω)

/-- The regularity and uniform tail integrability in Definition 2.1(i). -/
def IsPayoff (ν : Measure ℝ) (a : ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ x ≤ a, ContinuousWithinAt w (Icc x a) x) ∧
  (∀ x ≤ a, ∃ l, Tendsto w (𝓝[<] x) (𝓝 l)) ∧
  ContinuousWithinAt w (Iic a) a ∧
  (∃ b, HasDerivWithinAt w b (Iic a) a) ∧
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : ℝ, 1 < y →
    (∫⁻ z in Iic (-y), ⨆ u : Icc (y - 1) y, ENNReal.ofReal |w (a + u.1 + z)| ∂ν) ≤ C

/-- Penalties have nonpositive, nondecreasing values up to zero. -/
def IsPenalty (ν : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  IsPayoff ν 0 w ∧ MonotoneOn w (Iic 0) ∧ ∀ x ≤ 0, w x ≤ 0

/-- Affine continuation above a, with the given payoff below a. -/
noncomputable def affinePayoff (a b : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then w x else b * (x - a) + w a

/-- Equation (3.9), in the existing negative-jump coordinates. -/
def HasIntegrablePayoffTail (ν : Measure ℝ) (a : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, a < x → IntegrableOn (fun z => w (x + z)) (Iio (a - x)) ν

/-- The penalty-modified discounted generator in equation (3.10). -/
noncomputable def penaltyGenerator (L : SpectrallyNegativeLevy P 𝓕)
    (q a : ℝ) (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let η := ∫ ω, L.X 1 ω ∂P
  let tail := Iio (a - x)
  L.σ ^ 2 / 2 * iteratedDeriv 2 f x +
    (η + (∫ z in tail, -z ∂L.ν)) * deriv f x -
    (q + (L.ν tail).toReal) * f x +
    (∫ z in Ico (a - x) 0, f (x + z) - f x - deriv f x * z ∂L.ν) +
    ∫ z in tail, w (x + z) ∂L.ν

/-- The affine jump residual at a jump crossing a. -/
def affineResidual (a b : ℝ) (w : ℝ → ℝ) (x z : ℝ) : ℝ :=
  w (x + z) - w a + b * (a - x - z)

end AvramDividend.Penalty2015


