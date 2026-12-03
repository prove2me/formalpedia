-- Prove2me | Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
-- name    : Renaud2019_Parisian_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T19:59:03.060022+00:00
-- url     : https://prove2.me/theorems/52ceebc9-7646-5395-8bc2-e6e76d4e8ce9
-- title:
--   Exponential Parisian killing, singular dividend policies, scale functions and verification
-- statement:
--   The model retains left-continuous singular dividend controls and permits arbitrary real initial capital. It defines the actual independent exponential occupation-clock payoff, Poisson observation representation, equivalent occupation discount, second scale function, last minimising barrier, and the killed generator. All payoffs are nonnegative extended real integrals. The admissibility condition limits dividend jumps to available nonnegative surplus and forbids Stieltjes payments at negative reserves. The zero interface uses the right derivative, and the analytic regularity for stochastic verification includes matching first derivatives under unbounded variation. Existing classical process, scale, dividend and log-convex-tail definitions are reused.
--
--   The exponential threshold now uses the canonical Mathlib exponential measure; the first-passage clock, nonnegative second scale, off-zero generator and exponential-claim model reuse the existing Avram definitions. The original conventions at zero and negative reserves are retained where needed.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Sections 1–4 and Appendices A–B; documented corrections in mission description.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu
import Definitions.hex_a0.hex_50.Def_AvramDividend_Penalty2015_RecursiveBands
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {𝓕 : Filtration ℝ≥0 mΩ}

/-- The original model excludes monotone paths, and uses the usual filtration. -/
def UsualRiskModel (L : SpectrallyNegativeLevy P 𝓕) : Prop :=
  ¬ L.HasMonotonePaths ∧
  (∀ t : ℝ≥0, 𝓕 t = ⨅ s : Ioi t, 𝓕 s.1) ∧
  ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A

/-- Negative occupation time of a left-continuously controlled surplus. -/
def negativeOccupation (U : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  volume {s : ℝ | 0 < s ∧ s ≤ (t : ℝ) ∧ U s.toNNReal ω < 0}

/-- Strict crossing of the independent exponential occupation threshold.
An empty crossing set has infimum infinity. -/
def occupationRuin (U : ℝ≥0 → Ω → ℝ) (e : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : 0 < t ∧ ENNReal.ofReal e < negativeOccupation U t ω), (t : ℝ≥0∞)

/-- The rate-p exponential law on nonnegative real thresholds. -/
def exponentialThreshold (p : ℝ) : Measure ℝ :=
  ProbabilityTheory.expMeasure p

/-- A real time payment counts if it occurs strictly before the Parisian clock.
At time zero an independent positive exponential threshold cannot have expired. -/
def beforeClock (τ : ℝ≥0∞) : Set ℝ :=
  {t | 0 ≤ t ∧ ENNReal.ofReal t < τ}

/-- The intended admissibility conditions: no payment creates a negative reserve,
and the dividend Stieltjes measure assigns no mass to negative reserve times.
Controls are defined without access to the independent killing clock. -/
def IsParisianPolicy (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : Prop :=
  IsDividendStrategy 𝓕 D ∧
  Measurable (Function.uncurry D) ∧
  (∀ ω t, rightLimit D t ω - D t ω ≤ max 0 (riskProcess L x D t ω)) ∧
  ∀ ω, dividendMeasure D ω {s : ℝ | 0 ≤ s ∧ riskProcess L x D s.toNNReal ω < 0} = 0

/-- Actual conditional expectation over an independent exponential threshold. -/
def clockPolicyValue (L : SpectrallyNegativeLevy P 𝓕) (p q x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ e, ∫⁻ t in beforeClock (occupationRuin (riskProcess L x D) e ω),
    ENNReal.ofReal (Real.exp (-q*t)) ∂dividendMeasure D ω ∂exponentialThreshold p ∂P

/-- The equivalent infinite-horizon occupation-discounted objective (3).
Extended nonnegative integration retains infinite undiscounted values. -/
def occupationPolicyValue (L : SpectrallyNegativeLevy P 𝓕) (p q x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in Ici (0 : ℝ),
    ENNReal.ofReal (Real.exp (-q*t-p*(negativeOccupation (riskProcess L x D) t.toNNReal ω).toReal))
      ∂dividendMeasure D ω ∂P

/-- Value without ruin, and the value cut at classical strict lower passage.
The initial funded dividend is included even when the strict-passage infimum is zero. -/
def noRuinValue (L : SpectrallyNegativeLevy P 𝓕) (q x : ℝ) (D : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  occupationPolicyValue L 0 q x D

def classicalPolicyValue (L : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ ruinTime L x D ω},
    ENNReal.ofReal (Real.exp (-q*t)) ∂dividendMeasure D ω ∂P

/-- The supremum is over actual admissible policies for this initial reserve. -/
def optimalValue (L : SpectrallyNegativeLevy P 𝓕) (p q x : ℝ) : ℝ≥0∞ :=
  ⨆ (D : ℝ≥0 → Ω → ℝ) (_ : IsParisianPolicy L x D), clockPolicyValue L p q x D

/-- Strict upward passage from x to b. For x ≤ b this reuses the canonical
corrected Avram passage time; the original positive-time formula is retained
outside the domain of the exit theorem. -/
def firstUp (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  if x ≤ b then twoSidedExitUpTimeCorrected L (b-x) ω
  else ⨅ (t : ℝ≥0) (_ : 0 < t ∧ b < x + L.X t ω), (t : ℝ≥0∞)

def finiteDiscount (q : ℝ) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  if τ = ⊤ then 0 else ENNReal.ofReal (Real.exp (-q*τ.toReal))

/-- Rate-p killing at the independent observation times of a Poisson process.
The void law characterises the simple Poisson point process, with increasing,
locally finite times and the prescribed Lebesgue intensity. -/
def IsPoissonClock {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    (p : ℝ) (T : ℕ → Ξ → ℝ≥0) : Prop :=
  IsProbabilityMeasure Q ∧ (∀ n, Measurable (T n)) ∧
  (∀ η, 0 < T 0 η ∧ StrictMono (fun n => T n η) ∧ Tendsto (fun n => T n η) atTop atTop) ∧
  ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi 0 → volume A < ⊤ →
    Q {η | ∀ n, (T n η : ℝ) ∉ A} = ENNReal.ofReal (Real.exp (-p*(volume A).toReal))

def poissonRuin {Ξ : Type*} (U : ℝ≥0 → Ω → ℝ)
    (T : ℕ → Ξ → ℝ≥0) (ω : Ω) (η : Ξ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : U (T n η) ω < 0), (T n η : ℝ≥0∞)

def poissonPolicyValue {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    (T : ℕ → Ξ → ℝ≥0) (L : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ η, ∫⁻ t in beforeClock (poissonRuin (riskProcess L x D) T ω η),
    ENNReal.ofReal (Real.exp (-q*t)) ∂dividendMeasure D ω ∂Q ∂P

/-- The uncontrolled first-passage Laplace observable with occupation killing,
equivalent to the expected discounted exit before the independent Parisian clock. -/
def killedUpValue (L : SpectrallyNegativeLevy P 𝓕) (p q x b : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, let τ := firstUp L x b ω
    if τ = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (-q*τ.toReal-p*(negativeOccupation (fun t ω => x+L.X t ω) τ.toNNReal ω).toReal)) ∂P

/-- The largest nonnegative root of the Laplace exponent. -/
def phi (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ L.ψ a = r}

/-- The second scale function Z_q(x,theta). Reuse the Avram exponential scale
at nonnegative reserves; preserve the integral convention at negative arguments. -/
def secondScale (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (W : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  if 0 ≤ x then AvramDividend.Penalty2015.exponentialScale L q W θ x
  else Real.exp (θ*x) * (1-(L.ψ θ-q)*∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y)

def parisianScale (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  secondScale L q W (phi L (p+q)) x

/-- The right derivative at zero and ordinary derivative formula elsewhere
on the nonnegative axis, using the right-hand scale value W(0). -/
def parisianDeriv (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  phi L (p+q)*parisianScale L p q W x-p*W x

/-- Formula (8), evaluated for all real initial capital. -/
def barrierProfile (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (W : ℝ → ℝ) (b x : ℝ) : ℝ :=
  if x ≤ b then parisianScale L p q W x / parisianDeriv L p q W b
  else x-b+parisianScale L p q W b / parisianDeriv L p q W b

def actualBarrierValue (L : SpectrallyNegativeLevy P 𝓕) (p q b x : ℝ) : ℝ≥0∞ :=
  clockPolicyValue L p q x (barrierStrategy L x b)

def parisianMinimisers (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (W : ℝ → ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∀ x ≥ 0, parisianDeriv L p q W b ≤ parisianDeriv L p q W x}

def classicalMinimisers (W : ℝ → ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∀ x ≥ 0, scaleDeriv W b ≤ scaleDeriv W x}

/-- The candidate is the last global minimiser, only meaningful when attained.
The existence statements establish the requisite greatest-member condition. -/
def parisianBarrier (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ) : ℝ :=
  sSup (parisianMinimisers L p q W)

def classicalBarrier (W : ℝ → ℝ) : ℝ := sSup (classicalMinimisers W)

/-- The log-convex jump-size tail, reusing the signed-jump convention from
Loeffen and Renaud (2010), including the zero Lévy-measure case. -/
def LogConvexTail (L : SpectrallyNegativeLevy P 𝓕) : Prop :=
  LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail L.ν)

/-- At the interface zero, the bounded-variation generator uses the right
derivative; the Gaussian term uses the right second derivative there. -/
def boundaryDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then derivWithin f (Ici 0) 0 else deriv f x

def boundarySecond (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then derivWithin (boundaryDeriv f) (Ici 0) 0 else iteratedDeriv 2 f x

def jumpResidual (f : ℝ → ℝ) (x z : ℝ) : ℝ :=
  if x = 0 then
    f (x+z)-f x-boundaryDeriv f x*z*(Ioo (-1 : ℝ) 1).indicator 1 z
  else SpectrallyNegativeLevy.generatorIntegrand f x z

def killedGenerator (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (if x = 0 then
    L.c*boundaryDeriv f x+L.σ^2/2*boundarySecond f x+
      (∫ z in Iio (0 : ℝ), jumpResidual f x z ∂L.ν)
  else L.generator f x) - (q+(if x < 0 then p else 0))*f x

/-- Sufficient regularity for the corrected change-of-variable argument.
The candidate is continuous at the interface, smooth on either side;
unbounded variation requires smooth first fit at zero. -/
def VerificationRegular (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ContDiffOn ℝ 1 f (Ici 0) ∧ ContDiffOn ℝ 2 f (Iic 0) ∧
  (¬ L.BoundedVariation → ContDiffOn ℝ 2 f (Ioi 0) ∧ DifferentiableAt ℝ f 0) ∧
  (0 < L.σ → ContDiffOn ℝ 2 f (Ici 0)) ∧
  ∀ x, IntegrableOn (jumpResidual f x) (Iio 0) L.ν

def IsOptimalBarrier (L : SpectrallyNegativeLevy P 𝓕) (p q b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x : ℝ, IsParisianPolicy L x (barrierStrategy L x b) ∧
    actualBarrierValue L p q b x = optimalValue L p q x

/-- A policy family attained by a finite nonnegative candidate. -/
def RealisesValue (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (f : ℝ → ℝ) (D : ℝ → ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  ∀ x, IsParisianPolicy L x (D x) ∧ clockPolicyValue L p q x (D x) = ENNReal.ofReal (f x)

/-- The existing Avram exponential-claim model, reused for the zero-discount counterexample. -/
def ExponentialClaims (L : SpectrallyNegativeLevy P 𝓕) (d lam mu : ℝ) : Prop :=
  AvramDividend.Penalty2015.ExponentialClaims L d lam mu

end Renaud2019.Parisian


