-- Prove2me | Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu
-- name    : AvramDividend_Penalty2015_GerberShiu
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-01T19:07:33.888445+00:00
-- url     : https://prove2.me/theorems/459b4b1d-9cca-5530-b225-0220bb7f4665
-- title:
--   Gerber–Shiu functions and reflected exit
-- statement:
--   Define the stopped martingale characterisation and the canonical Gerber–Shiu convolution, its ruin coefficient, reflected surplus and regulator costs, and the exponential and polynomial scale families.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Definitions 5.1, 5.2 and 5.8 and equations (5.9)–(5.10).

import Definitions.hex_c6.hex_70.Def_AvramDividend_Penalty2015_Generator

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical
open scoped _root_.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The strict right inverse of the Laplace exponent on its increasing branch. -/
noncomputable def phi (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ) : ℝ :=
  sInf {θ : ℝ | 0 ≤ θ ∧ q < L.ψ θ}

/-- Translate a payoff so its boundary sits at zero. -/
def shiftPayoff (a : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ := w (a + y)

/-- The affine generator source term in equation (5.5). -/
noncomputable def gerberSource (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  penaltyGenerator L q 0 w (affinePayoff 0 (derivWithin w (Iic 0) 0) w) y

/-- The canonical Gerber–Shiu function from the convolution in equation (5.4). -/
noncomputable def gerberFunction (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then w x else
    w 0 + derivWithin w (Iic 0) 0 * x -
      ∫ y in (0 : ℝ)..x, W (x - y) * gerberSource L q w y

/-- The boundary agreement and stopped martingale in Definition 5.1. -/
def IsGerberShiu (L : SpectrallyNegativeLevy P 𝓕) (q a : ℝ)
    (w F : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, x < a → F (x - a) = w x) ∧
  ∀ x : ℝ, a ≤ x →
    Martingale (stoppedPayoff q (surplus L x) (fun y => F (y - a))
      (entranceTime (surplus L x) (Iio a))) 𝓕 P

/-- Downward jumps that overshoot zero contribute this payoff difference. -/
noncomputable def jumpPayoff (ν : Measure ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Iio (-y), w (y + z) - w 0 ∂ν

/-- The coefficient in the unrestricted ruin identity, equation (5.9). -/
noncomputable def gerberCoefficient (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (w : ℝ → ℝ) : ℝ :=
  L.σ ^ 2 / 2 * derivWithin w (Iic 0) 0 + q / phi L q * w 0 -
    ∫ y in Ioi (0 : ℝ), Real.exp (-(phi L q * y)) * jumpPayoff L.ν w y

/-- The usual second scale function on the nonnegative half-line. -/
noncomputable def secondScale (q : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 + q * (∫ y in (0 : ℝ)..x, W y)

/-- The running regulator for reflection of X from above at b. -/
noncomputable def upperRegulator (X : ℝ≥0 → Ω → ℝ)
    (b : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ⨆ s : Icc (0 : ℝ≥0) t, max 0 (X s.1 ω - b)

/-- The Lebesgue–Stieltjes measure of a nondecreasing path. -/
noncomputable def stieltjesMeasure (g : ℝ → ℝ) : Measure ℝ :=
  if h : Monotone g then h.stieltjesFunction.measure else 0

/-- Extend the regulator by zero before time zero to retain any initial atom. -/
noncomputable def regulatorMeasure (D : ℝ≥0 → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  stieltjesMeasure fun t => if t < 0 then 0 else D t.toNNReal ω

/-- Discounted integral of a regulator up to and including its stopping time. -/
noncomputable def stoppedRegulator (q : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0∞) (ω : Ω) : ℝ :=
  ∫ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ τ ω},
    Real.exp (-q * s) ∂regulatorMeasure D ω

/-- The exponentially tilted scale function in equation (5.17). -/
noncomputable def exponentialScale (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (v x : ℝ) : ℝ :=
  if x < 0 then Real.exp (v * x) else
    Real.exp (v * x) + (q - L.ψ v) *
      (∫ y in (0 : ℝ)..x, Real.exp (v * (x - y)) * W y)

/-- The kth right derivative in the exponential tilt at zero. -/
noncomputable def polynomialScale (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  iteratedDerivWithin k (fun v => exponentialScale L q W v x) (Ici 0) 0

end AvramDividend.Penalty2015


