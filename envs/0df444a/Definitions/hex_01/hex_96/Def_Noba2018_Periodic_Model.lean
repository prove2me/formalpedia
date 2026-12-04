-- Prove2me | Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
-- name    : Noba2018_Periodic_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-03T19:41:07.359361+00:00
-- url     : https://prove2.me/theorems/019601da-017e-5509-aded-7e35c1d14eb4
-- title:
--   Independent Poisson decisions, periodic reflection and scale-function valuation
-- statement:
--   The shared Avram Lévy model, scale functions, generator and controlled surplus are reused, with the KLP complete-monotonicity and smoothness predicates and the existing LevyFoundations Poisson count law. The model defines independent, locally finite observation times with nonanticipating increments, actual payments from a left-continuous adapted process, post-payment reserve, continuously monitored ruin, discounted dividend sum and actual periodic reflection by a record recursion. It defines the integrated scales, exponential tilt using the existing Gerber–Shiu scale, periodic value formula, smooth-fit function, barrier candidate, intervention maximum and scale-mixture representation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Sections 2–6.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_df.hex_60.Def_levy_foundations_isPoissonProcess
import Mathlib.Probability.Distributions.Exponential
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The source's nonmonotone risk-process regime and usual filtration. -/
def RiskModel (L : SpectrallyNegativeLevy P 𝓕) : Prop :=
  ¬ L.HasMonotonePaths ∧ 𝓕.IsRightContinuous ∧
  ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A

/-- Count observations through time t; Nat.card is used only for finite sets. -/
def count {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℕ :=
  Nat.card {n : ℕ // T n ω ≤ t}

/-- A simple independent rate-r Poisson observation sequence. The future
joint increments of the risk and observation processes are independent of
the past, excluding joint anticipation. -/
def IsObservationClock (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) : Prop :=
  0 < r ∧ (∀ n, Measurable (T n)) ∧
  (∀ ω, 0 < T 0 ω ∧ StrictMono (fun n => T n ω) ∧
    Tendsto (fun n => T n ω) atTop atTop) ∧
  LevyFoundations.IsPoissonProcess (count T) (Real.toNNReal r) P ∧
  Adapted 𝓕 (count T) ∧
  IndepFun (fun ω n => T n ω) (fun ω t => L.X t ω) P ∧
  ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (L.X t ω-L.X s ω, count T t ω-count T s ω)) inferInstance) (𝓕 s) P

/-- The amount chosen at each observation from the left-continuous adapted
payment-rate process. No observation occurs at zero. -/
def paid (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' n, if T n ω ≤ t then a n ω else 0

def paidBefore (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' n, if T n ω < t then a n ω else 0

def reserve (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  riskProcess L x (paid T a)

def available (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  x + L.X (T n ω) ω - paidBefore T a (T n ω) ω

def ruin (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) : Ω → ℝ≥0∞ :=
  ruinTime L x (paid T a)

/-- The source's predictable càglàd payment process, capped at the
nonnegative available reserve at each observation. A common jump of the
risk process and clock has probability zero, to be proved separately. -/
def IsPolicy (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (a n)) ∧
  (∀ᵐ ω ∂P, ∀ n, 0 ≤ a n ω ∧ a n ω ≤ max 0 (available L x T a n ω)) ∧
  ∃ v : ℝ≥0 → Ω → ℝ, Adapted 𝓕 v ∧ Measurable (Function.uncurry v) ∧
    (∀ ω t, ContinuousWithinAt (fun s => v s ω) (Iic t) t) ∧
    (∀ ω t, ∃ l : ℝ, Tendsto (fun s => v s ω) (𝓝[>] t) (𝓝 l)) ∧
    ∀ᵐ ω ∂P, ∀ n, a n ω = v (T n ω) ω

/-- Sum of discounted payments through the continuously monitored ruin time,
including a funded payment at ruin when the strict crossing infimum equals
the observation time. -/
def policyValue (L : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n, if (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
    ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0 ∂P

def optimalValue (L : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (T : ℕ → Ω → ℝ≥0) : ℝ≥0∞ :=
  ⨆ (a : ℕ → Ω → ℝ) (_ : IsPolicy L x T a), policyValue L q x T a

/-- Cumulative record of the excess observed above b. The finite record
recursion is the actual pathwise periodic reflection, including at zero. -/
def barrierRecord (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ)
    (T : ℕ → Ω → ℝ≥0) (ω : Ω) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (barrierRecord L x b T ω n) (x+L.X (T n ω) ω-b)

def barrierPayments (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ)
    (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  barrierRecord L x b T ω (n+1) - barrierRecord L x b T ω n

def actualBarrier (L : SpectrallyNegativeLevy P 𝓕) (q x b : ℝ)
    (T : ℕ → Ω → ℝ≥0) : ℝ≥0∞ :=
  policyValue L q x T (barrierPayments L x b T)

def phi (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ) : ℝ :=
  sSup {θ : ℝ | 0 ≤ θ ∧ L.ψ θ = q}

/-- Extended right slope at zero, defined by difference quotients.
This avoids ordinary deriv's totalisation at atoms of a BV jump measure. -/
def rightSlopeZero (W : ℝ → ℝ) : EReal :=
  Filter.liminf (fun x : ℝ => (((W x-W 0)/x : ℝ) : EReal)) (𝓝[>] 0)

def downExitValue (L : SpectrallyNegativeLevy P 𝓕) (q a x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω,
    if twoSidedExitDownTimeCorrected L (-x) ω < twoSidedExitUpTimeCorrected L (a-x) ω then
      ENNReal.ofReal (Real.exp (-q*(twoSidedExitDownTimeCorrected L (-x) ω).toReal))
    else 0 ∂P

def Wbar (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, W y

def Wdouble (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  Wbar (Wbar W) x

def Z (q : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  1+q*Wbar W x

def Ztilt (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W : ℝ → ℝ) : ℝ → ℝ :=
  AvramDividend.Penalty2015.exponentialScale L q W (phi L (q+r))

def g (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  phi L (q+r)*Ztilt L q r W x-r*W x

def convolution (W V : ℝ → ℝ) (b x : ℝ) : ℝ :=
  if x ≤ b then 0 else ∫ y in (0 : ℝ)..(x-b), V y*W (x-y)

def profile (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W V : ℝ → ℝ) (b x : ℝ) : ℝ :=
  r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b)) /
    (phi L (q+r)*g L q r W b)-r*Wdouble V (x-b)

def smoothFit (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W : ℝ → ℝ) (b : ℝ) : Prop :=
  r*deriv W b = phi L (q+r)*g L q r W b

def h (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W : ℝ → ℝ) (b : ℝ) : ℝ :=
  Real.exp (-phi L (q+r)*b)*(r*deriv W b-phi L (q+r)*g L q r W b)

def hPositiveAtZero (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W : ℝ → ℝ) : Prop :=
  ((phi L (q+r)^2/r-phi L (q+r)*W 0 : ℝ) : EReal) < derivZeroPlus W

def candidate (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ) (W : ℝ → ℝ) : ℝ :=
  sSup (insert 0 {b : ℝ | 0 < b ∧ 0 ≤ h L q r W b})

def classicalBarrier (W : ℝ → ℝ) : ℝ := (cstar W).toReal

def discountedGenerator (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  L.generator f x-q*f x

def intervention (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ l ∈ Icc (0 : ℝ) x, y = l+f (x-l)-f x}

/-- The finite positive mixing measure in the completely monotone
scale-function representation. Its coefficient is 1/ψ'(Φ(q)). -/
def ScaleMixture (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (W : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ μ (Iic 0) = 0 ∧
  ∀ x > 0, W x = Real.exp (phi L q*x)/deriv L.ψ (phi L q) -
    ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ

def mixtureK (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ) (μ : Measure ℝ) : ℝ :=
  r*(1/(phi L (q+r)*deriv L.ψ (phi L (q+r))) +
    ∫ t in Ioi (0 : ℝ), 1/t ∂μ)

def mixtureG (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W : ℝ → ℝ) (t b : ℝ) : ℝ :=
  t+r*W 0+r*(∫ u in (0 : ℝ)..b, Real.exp (u*t)*deriv W u) -
    Real.exp (t*b)*phi L (q+r)*g L q r W b/t

end Noba2018.Periodic


