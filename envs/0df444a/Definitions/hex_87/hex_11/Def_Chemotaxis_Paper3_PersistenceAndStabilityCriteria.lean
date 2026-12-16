-- Prove2me | Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
-- name    : Chemotaxis_Paper3_PersistenceAndStabilityCriteria
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:35.293972+00:00
-- url     : https://prove2.me/theorems/87110039-1433-5892-8349-0e4c6e8cf1df
-- title:
--   Equilibria, long-time conditions, and Neumann spectral thresholds
-- statement:
--   On a bounded domain $\Omega$, the positive equilibrium is defined for $a>0$ and $b>0$. The minimal equilibrium is parameterized by a prescribed $u_*\in\mathbb R$ with no sign restriction in its definition. The respective pairs are
--
--   $$
--   \left((a/b)^{1/\alpha},\frac{\nu}{\mu}(a/b)^{\gamma/\alpha}\right),\qquad \left(u_*,\frac{\nu}{\mu}u_*^\gamma\right).
--   $$
--
--   The positivity condition recorded for a global classical solution requires $u(t,x)>0$ for every $t>0$ and every interior point $x\in\Omega$. It does not require a positive spatial infimum at each such time. An eventual lower bound by $\delta$ requires $\delta>0$ and $\inf_{x\in\Omega}u(t,x)\ge\delta$ for all sufficiently large $t$. The corresponding lower limit is $\liminf_{t\to\infty}\inf_{x\in\Omega}u(t,x)$. Uniform convergence to a constant $c$ means $\|u(t,\cdot)-c\|_\infty\to0$ as $t\to\infty$. The prescribed initial mass condition is $\int_\Omega u(0,x)\,dx=|\Omega|u_*$. The stability framework also records a $C^1$ distance and a distance indexed by two real parameters.
--
--   Neumann spectral data consist of a sequence $(\lambda_n)_{n\in\mathbb N}$ and a distinguished first nonzero value $\lambda_*$. The required conditions are $\lambda_0=0$, $\lambda_n\ge0$ for every $n$, $\lambda_*>0$, and $\lambda_n>0$ and $\lambda_*\le\lambda_n$ for every $n\ne0$. On the unit interval with Neumann boundary conditions the data are $\lambda_n=n^2\pi^2$ and $\lambda_*=\pi^2$. The auxiliary spectral fact is that these data satisfy the stated conditions.
--
--   For a mode value $\lambda$, the growth rate has baseline $-\lambda-a\alpha$ and sensitivity coefficient $C(\lambda)$. The quotient threshold $q(\lambda)$, the explicit threshold expression $Q(\lambda)$, and the infimum over nonzero modes are defined by
--
--   $$
--   \begin{gathered}
--   C(\lambda)=\frac{\nu\gamma u_*^{m+\gamma-1}\lambda}{(1+v_*)^\beta(\mu+\lambda)},\qquad
--   \sigma(\lambda)=-\lambda-a\alpha+\chi_0 C(\lambda),\\
--   q(\lambda)=\frac{\lambda+a\alpha}{C(\lambda)},\qquad
--   Q(\lambda)=\frac{(1+v_*)^\beta}{\nu\gamma u_*^{m+\gamma-1}}\frac{(\lambda+a\alpha)(\mu+\lambda)}{\lambda},\\
--   \chi^*=\inf\{Q(\lambda_n)\mid n\in\mathbb N,\ n\ne0\}.
--   \end{gathered}
--   $$
--
--   Linear stability requires $\sigma(\lambda_n)<0$ for every $n\ne0$. Linear instability requires $\sigma(\lambda_n)>0$ for at least one $n\ne0$. The separate sensitivity comparisons require $\chi_0<q(\lambda_n)$ for every $n\ne0$, or $q(\lambda_n)<\chi_0$ for at least one $n\ne0$, respectively.
--
--   These definitions specify the reference states, mass and long-time conditions, and modewise criteria used in the stability analysis. The critical sensitivity is the infimum of the explicit thresholds over nonzero Neumann modes.
-- source:
--   Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean, lines 22-2929, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
abbrev BoundedDomainData := Chemotaxis.Paper2.BoundedDomainData
def positiveEquilibrium (p : CM2Params) (_hab : 0 < p.a ∧ 0 < p.b) : ℝ × ℝ :=
  ((p.a / p.b) ^ (1 / p.α),
    p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ)
def minimalEquilibrium (p : CM2Params) (uStar : ℝ) : ℝ × ℝ :=
  (uStar, p.ν / p.μ * uStar ^ p.γ)
/-- Spatial positivity in Definition 2.1.
The paper's "positive global classical solution" (Def 2.1) carries, for each
time `t ∈ (0, ∞)`, a *per-time spatial floor* `inf_{Ω} u(t, ·) > 0`
(`∃ η > 0, ∀ x, η ≤ u t x`).  The conjunct below only records pointwise
positivity on the *open* interior `D.inside`, which is strictly weaker.

The stronger per-time floor is intentionally NOT encoded here, for two
independent reasons:

* It is *unprovable* from the committed abstract interface.  `BoundedDomainData.Point`
  is a bare `Type` with no topology/compactness, and `infValue : (Point → ℝ) → ℝ`
  is an abstract functional with no axiom linking it to `⨅ x, f x`.  Upgrading
  open-interior positivity + continuity-on-`Ω̄` to a uniform floor is the Neumann
  strong-maximum-principle on compact time slabs — a genuine analytic theorem
  that this abstract layer deliberately does not carry (witness the `not_forall_*`
  no-go counterexamples below on degenerate domains where `infValue ≡ 0`).

* It is *unneeded* by the consumers.  Every `Theorem_2_x` proof (persistence
  2.1, stability 2.3/2.4/2.5) consumes the positivity field only pointwise, via
  `PositiveGlobalBoundedSolution.pos`; none uses a uniform spatial floor.

Strengthening the conjunct (option (a)) would break all 15+ producers — the
canonical `of_global_bounded` plus every constant-witness counterexample —
across this file and the 5 downstream proof files, and `of_global_bounded`
itself cannot supply the floor (same compactness gap).  Hence the statement is
kept at pointwise positivity and the faithfulness upgrade is deferred to a
future PDE-interface layer that equips `Point` with a compact topology and ties
`infValue` to the pointwise infimum. -/
def PositiveGlobalBoundedSolution
    (D : BoundedDomainData) (p : CM2Params)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  IsPaper2GlobalClassicalSolution D p u v ∧
    IsPaper2Bounded D u ∧
    ∀ t x, 0 < t → x ∈ D.inside → 0 < u t x
def EventuallyLowerBound
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ᶠ t in atTop, δ ≤ D.infValue (u t)
def liminfInfValue
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) : ℝ :=
  Filter.liminf (fun t => D.infValue (u t)) atTop
def UniformConvergesInSup
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun t => D.supNorm (fun x => u t x - a)) atTop (𝓝 0)
def HasInitialMass
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (uStar : ℝ) : Prop :=
  D.integral (u 0) = D.volume * uStar
structure SpectralData where
  eigenvalue : ℕ → ℝ
  firstNonzero : ℝ
structure HasNeumannSpectrum (S : SpectralData) : Prop where
  zero_eigenvalue : S.eigenvalue 0 = 0
  eigenvalue_nonneg : ∀ n : ℕ, 0 ≤ S.eigenvalue n
  eigenvalue_pos_of_ne_zero : ∀ n : ℕ, n ≠ 0 → 0 < S.eigenvalue n
  firstNonzero_pos : 0 < S.firstNonzero
  firstNonzero_le_eigenvalue : ∀ n : ℕ, n ≠ 0 → S.firstNonzero ≤ S.eigenvalue n
/-- The one-dimensional Neumann spectrum on the unit interval:
`λ_n = n^2 π^2`, with first nonzero mode `π^2`. -/
def unitIntervalNeumannSpectrum : SpectralData where
  eigenvalue := fun n => (n : ℝ) ^ 2 * Real.pi ^ 2
  firstNonzero := Real.pi ^ 2
/-- The concrete unit-interval spectrum satisfies the spectral positivity and
first-mode lower-bound interface used by the Paper3 linear theory. -/
lemma unitIntervalNeumannSpectrum_hasNeumannSpectrum :
    HasNeumannSpectrum unitIntervalNeumannSpectrum := by
  refine
    { zero_eigenvalue := ?_
      eigenvalue_nonneg := ?_
      eigenvalue_pos_of_ne_zero := ?_
      firstNonzero_pos := ?_
      firstNonzero_le_eigenvalue := ?_ }
  · simp [unitIntervalNeumannSpectrum]
  · intro n
    exact mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg Real.pi)
  · intro n hn
    have hn_real_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast hn
    exact mul_pos (sq_pos_of_ne_zero hn_real_ne)
      (sq_pos_of_ne_zero (ne_of_gt Real.pi_pos))
  · exact sq_pos_of_ne_zero (ne_of_gt Real.pi_pos)
  · intro n hn
    have hn_nat : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hn_real : (1 : ℝ) ≤ n := by
      exact_mod_cast hn_nat
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    calc
      unitIntervalNeumannSpectrum.firstNonzero
          = (1 : ℝ) * Real.pi ^ 2 := by
            simp [unitIntervalNeumannSpectrum]
      _ ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 :=
            mul_le_mul_of_nonneg_right hn_sq (sq_nonneg Real.pi)
      _ = unitIntervalNeumannSpectrum.eigenvalue n := by
            simp [unitIntervalNeumannSpectrum]
def sigma
    (p : CM2Params) (uStar vStar lambdaN : ℝ) : ℝ :=
  -lambdaN +
    p.χ₀ * p.ν * p.γ *
      (uStar ^ (p.m + p.γ - 1) * lambdaN) /
        ((1 + vStar) ^ p.β * (p.μ + lambdaN)) -
    p.a * p.α
def sigmaBase (p : CM2Params) (lambdaN : ℝ) : ℝ :=
  -lambdaN - p.a * p.α
def sigmaChemCoefficient
    (p : CM2Params) (uStar vStar lambdaN : ℝ) : ℝ :=
  p.ν * p.γ *
    (uStar ^ (p.m + p.γ - 1) * lambdaN) /
      ((1 + vStar) ^ p.β * (p.μ + lambdaN))
def sigmaCriticalChi
    (p : CM2Params) (uStar vStar lambdaN : ℝ) : ℝ :=
  (lambdaN + p.a * p.α) /
    sigmaChemCoefficient p uStar vStar lambdaN
/-- The explicit per-mode factor appearing inside the paper's critical
sensitivity threshold `(2.10)`.  The paper's `χ*` is the infimum of these
quantities over the nonzero Neumann modes. -/
def sigmaCriticalChiPaperFormula
    (p : CM2Params) (uStar vStar lambdaN : ℝ) : ℝ :=
  ((1 + vStar) ^ p.β /
      (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
    ((lambdaN + p.a * p.α) * (p.μ + lambdaN) / lambdaN)
/-- The nonzero-mode values whose infimum is the paper's critical sensitivity
threshold `(2.10)`. -/
def paperCriticalSensitivitySet
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Set ℝ :=
  {χ | ∃ n : ℕ, n ≠ 0 ∧
    χ = sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n)}
/-- Paper3's critical sensitivity threshold `χ*`, represented as the infimum
of the explicit nonzero-mode values in `(2.10)`. -/
def paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : ℝ :=
  sInf (paperCriticalSensitivitySet S p uStar vStar)
def LinearlyStable
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → sigma p uStar vStar (S.eigenvalue n) < 0
def LinearlyUnstable
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ 0 < sigma p uStar vStar (S.eigenvalue n)
/-- The sensitivity is below every nonzero-mode linear critical threshold. -/
def BelowAllLinearCriticalThresholds
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    p.χ₀ < sigmaCriticalChi p uStar vStar (S.eigenvalue n)
/-- The sensitivity is above at least one nonzero-mode linear critical threshold. -/
def AboveSomeLinearCriticalThreshold
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧
    sigmaCriticalChi p uStar vStar (S.eigenvalue n) < p.χ₀
structure StabilityNorms (D : BoundedDomainData) where
  c1Distance : (D.Point → ℝ) → (D.Point → ℝ) → ℝ
  xpSigmaDistance : ℝ → ℝ → (D.Point → ℝ) → (D.Point → ℝ) → ℝ
structure CompactnessData (D : BoundedDomainData) where
  locallyConverges :
    (ℕ → ℝ → D.Point → ℝ) → (ℝ → D.Point → ℝ) → Prop
  upperEnvelope : (D.Point → ℝ) → ℝ
  neumannResolventGradientBound :
    (mu nu : ℝ) → (D.Point → ℝ) → ℝ → Prop
def EntireClassicalSolution
    (D : BoundedDomainData) (p : CM2Params)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ T > 0, IsPaper2ClassicalSolution D p T
    (fun t x => u (t - T / 2) x)
    (fun t x => v (t - T / 2) x)
def UniformRegularityConclusion
    (D : BoundedDomainData) (_p : CM2Params)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ T > 0, D.classicalRegularity T u v
def TimeTranslateCompactnessConclusion
    (D : BoundedDomainData) (p : CM2Params) (K : CompactnessData D)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ times : ℕ → ℝ, Tendsto times atTop atTop →
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
    ∃ uInf vInf : ℝ → D.Point → ℝ,
      K.locallyConverges (fun n t x => u (t + times (subseq n)) x) uInf ∧
      K.locallyConverges (fun n t x => v (t + times (subseq n)) x) vInf ∧
      EntireClassicalSolution D p uInf vInf
def InitialContinuityConclusion
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uConst : ℝ) : Prop :=
  ∀ sigma pNorm eps, 1 / 2 < sigma → 1 < pNorm → 0 < eps →
    ∃ delta > 0, ∃ T0 > 0, ∃ T > T0,
      ∀ u₀ : D.Point → ℝ,
      ∀ u v uConstSol vConstSol : ℝ → D.Point → ℝ,
        PositiveInitialDatum D u₀ →
        PositiveInitialDatum D (fun _ : D.Point => uConst) →
        D.supNorm (fun x => u₀ x - uConst) ≤ delta →
        IsPaper2ClassicalSolution D p T u v →
        InitialTrace D u₀ u →
        IsPaper2ClassicalSolution D p T uConstSol vConstSol →
        InitialTrace D (fun _ : D.Point => uConst) uConstSol →
          N.xpSigmaDistance sigma pNorm (u T0) (uConstSol T0) ≤ eps
def UpperEnvelopeMonotonicityConclusion
    (D : BoundedDomainData) (p : CM2Params) (K : CompactnessData D)
    (u : ℝ → D.Point → ℝ) : Prop :=
  (p.χ₀ ≤ 0 → 0 < p.a → 0 < p.b →
    ∀ t₀, 0 < t₀ →
      (p.a / p.b) ^ (1 / p.α) < K.upperEnvelope (u t₀) →
      ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ →
        K.upperEnvelope (u t₂) ≤ K.upperEnvelope (u t₁)) ∧
  (p.χ₀ ≤ 0 → p.a = 0 → p.b = 0 →
    ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ →
      K.upperEnvelope (u t₂) ≤ K.upperEnvelope (u t₁))
def ExponentialC1Convergence
    (D : BoundedDomainData) (N : StabilityNorms D)
    (u v : ℝ → D.Point → ℝ) (uStar vStar : ℝ) : Prop :=
  ∃ C > 0, ∃ rate > 0, ∀ t, 0 ≤ t →
    N.c1Distance (u t) (fun _ => uStar) +
      N.c1Distance (v t) (fun _ => vStar) ≤ C * Real.exp (-rate * t)
def ExponentialC1ConvergenceWith
    (D : BoundedDomainData) (N : StabilityNorms D)
    (u v : ℝ → D.Point → ℝ) (uStar vStar C rate : ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    N.c1Distance (u t) (fun _ => uStar) +
      N.c1Distance (v t) (fun _ => vStar) ≤ C * Real.exp (-rate * t)
def SupCloseToConstant
    (D : BoundedDomainData) (u₀ : D.Point → ℝ) (uStar δ : ℝ) : Prop :=
  D.supNorm (fun x => u₀ x - uStar) < δ
lemma SupCloseToConstant.lt
    {D : BoundedDomainData} {u₀ : D.Point → ℝ} {uStar δ : ℝ}
    (h : SupCloseToConstant D u₀ uStar δ) :
    D.supNorm (fun x => u₀ x - uStar) < δ :=
  h
def proposition12CounterParams : CM2Params where
  N := 1
  hN := by norm_num
  α := 1
  γ := 1
  m := 1
  μ := 1
  ν := 1
  χ₀ := 0
  a := 0
  b := 0
  β := 0
  hα := by norm_num
  hγ := by norm_num
  hm := by norm_num
  hμ := by norm_num
  hν := by norm_num
  ha := by norm_num
  hb := by norm_num
  hβ := by norm_num
def Proposition_1_3
    (D : BoundedDomainData) (p : CM2Params) (C : Paper2Constants p) : Prop :=
  0 < p.a → 0 < p.b → 1 ≤ p.m → StrongLogisticCondition p C →
    ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
      ∃ u v : ℝ → D.Point → ℝ,
        IsPaper2GlobalClassicalSolution D p u v ∧
        InitialTrace D u₀ u ∧
        IsPaper2Bounded D u
def Proposition_1_4 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  p.m = 1 → 1 ≤ p.β →
    ((p.a = 0 ∧ p.b = 0) ∨ (0 ≤ p.a ∧ 0 < p.b)) →
      p.χ₀ < chiBeta p →
        ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
          ∃ u v : ℝ → D.Point → ℝ,
            IsPaper2GlobalClassicalSolution D p u v ∧
            InitialTrace D u₀ u ∧
            IsPaper2Bounded D u
def GloballyAsymptoticallyStableNonminimal
    (D : BoundedDomainData) (p : CM2Params) (uStar _vStar : ℝ) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
      UniformConvergesInSup D u uStar
def GloballyAsymptoticallyStableMinimal
    (D : BoundedDomainData) (p : CM2Params) (uStar _vStar : ℝ) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
    HasInitialMass D u uStar →
      UniformConvergesInSup D u uStar
structure Paper3Constants (D : BoundedDomainData) (p : CM2Params) where
  chiCritical : ℝ → ℝ
  chiStrong1 : ℝ → ℝ
  chiStrong2 : ℝ → ℝ
  chiStrong3 : ℝ → ℝ
  chiStrong4 : ℝ → ℝ
  chiMinimal1 : ℝ → ℝ
  chiMinimal2 : ℝ → ℝ
  eventualMinimalUBound : ℝ → ℝ
  gaussianLowerConst : ℝ
  gaussianLowerConst_pos : 0 < gaussianLowerConst
/-- The constants package uses the paper's concrete spectral formula `(2.10)`
for the linear critical sensitivity. -/
def Paper3ConstantsUsesCriticalSpectrum
    (S : SpectralData) (p : CM2Params) {D : BoundedDomainData}
    (C : Paper3Constants D p) : Prop :=
  ∀ uStar : ℝ, 0 < uStar →
    C.chiCritical uStar =
      paperCriticalSensitivity S p uStar (p.ν / p.μ * uStar ^ p.γ)
def betaTilde (beta : ℝ) : ℝ :=
  positivePart (min 1 (2 * beta - 1))
def CAlphaGamma (alpha gamma : ℝ) : ℝ :=
  if alpha < 1 then
    (alpha + 1) ^ 2 / (4 * alpha)
  else if gamma ≤ 1 then
    1
  else
    gamma ^ 2 / (2 * gamma - 1)
def chiStrong1Formula (p : CM2Params) (uStar vStar : ℝ) : ℝ :=
  Real.sqrt
    (p.b *
      (16 * (1 + betaTilde p.β * vStar) * p.μ /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2))))
def chiBarFormula (p : CM2Params) : ℝ :=
  if p.m = 1 then
    p.a / (2 * p.μ * Theta_beta (p.β - 1))
  else
    p.b / (p.μ * Theta_beta (p.β - 1))
def vABLowerFormula (p : CM2Params) : ℝ :=
  if p.m = 1 then
    p.ν / p.μ * (p.a / (2 * p.b)) ^ (p.γ / p.α)
  else
    p.ν / p.μ *
      (min 1
        ((p.a / (2 * p.b)) ^
          max (1 / (p.m - 1)) (1 / p.α))) ^ p.γ
def chiStrong2Formula (p : CM2Params) (uStar : ℝ) : ℝ :=
  min (chiBarFormula p)
    (Real.sqrt
      (p.b *
        (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ /
          ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
            uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)))))
def chiStrong3Formula (p : CM2Params) (M0 uStar vStar : ℝ) : ℝ :=
  p.a / (p.ν * uStar ^ (p.m + p.γ - 1)) *
    (1 / (2 + p.β * vStar * M0 ^ 2))
def chiStrong4Formula (p : CM2Params) (M0 uStar : ℝ) : ℝ :=
  min (chiBarFormula p)
    ((1 + vABLowerFormula p) ^ p.β *
      chiStrong3Formula p M0 uStar
        (p.ν / p.μ * uStar ^ p.γ))
def minimalVLowerFormula
    (COmega gamma uStar uBar : ℝ) : ℝ :=
  COmega *
    if gamma ≤ 1 then
      uStar * uBar ^ (gamma - 1)
    else
      uStar ^ gamma
def GammaMinimalFormula
    (gamma uStar uBar : ℝ) : ℝ :=
  if gamma ≤ 1 then
    uStar ^ (gamma - 1) * uBar
  else
    gamma * uBar ^ gamma
def chiMinimal1Formula
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : ℝ :=
  min (min (chiBeta p / 2) (Real.sqrt (chiBeta p)))
    (2 * Real.sqrt (p.μ * lambdaStar) * (1 + vLower) ^ p.β /
      (p.ν * GammaMinimalFormula p.γ uStar uBar))
def chiMinimal2Formula
    (p : CM2Params) (uBar vLower : ℝ) : ℝ :=
  min (min (chiBeta p / 2) (Real.sqrt (chiBeta p)))
    (p.μ * (1 + vLower) ^ p.β / (p.ν * uBar))
def EventuallyUpperBoundMinimalConclusion
    (D : BoundedDomainData) (p : CM2Params) (C : Paper3Constants D p)
    (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ uStar > 0, HasInitialMass D u uStar →
    ∀ᶠ t in atTop, D.supNorm (u t) ≤ C.eventualMinimalUBound uStar
/-- Nonminimal stability condition written directly with the explicit strong
threshold formulas, instead of the `Paper3Constants` threshold fields. -/
def NonminimalGlobalStabilityFormulaCondition
    (p : CM2Params) (uStar vStar M0 : ℝ) : Prop :=
  (1 ≤ p.m ∧ p.α + 1 ≥ 2 * p.γ ∧
      0 < p.χ₀ ∧ p.χ₀ < chiStrong1Formula p uStar vStar) ∨
    (1 ≤ p.m ∧ 1 ≤ p.β ∧ p.α + 1 ≥ 2 * p.γ ∧
      0 < p.χ₀ ∧ p.χ₀ < chiStrong2Formula p uStar) ∨
    (1 ≤ p.m ∧ 1 ≤ p.γ ∧
      p.α + 1 ≥ p.m + p.γ + (if p.β = 0 then 0 else p.γ) ∧
      p.χ₀ < chiStrong3Formula p M0 uStar vStar) ∨
    (1 ≤ p.m ∧ 1 ≤ p.β ∧ 1 ≤ p.γ ∧
      p.α + 1 ≥ p.m + 2 * p.γ ∧
      p.χ₀ < chiStrong4Formula p M0 uStar)
def MinimalGlobalStabilityCondition
    (D : BoundedDomainData) (p : CM2Params) (C : Paper3Constants D p)
    (uStar : ℝ) : Prop :=
  (0 < p.χ₀ ∧ p.χ₀ < C.chiMinimal1 uStar) ∨
    (p.γ = 1 ∧ 0 < p.χ₀ ∧ p.χ₀ < C.chiMinimal2 uStar)
/-- Minimal-model stability condition written directly with the explicit
threshold formulas, instead of the `Paper3Constants` threshold fields. -/
def MinimalGlobalStabilityFormulaCondition
    (p : CM2Params) (uStar uBar vLower : ℝ) : Prop :=
  (0 < p.χ₀ ∧
      p.χ₀ < chiMinimal1Formula p 1 uStar uBar vLower) ∨
    (p.γ = 1 ∧ 0 < p.χ₀ ∧
      p.χ₀ < chiMinimal2Formula p uBar vLower)
def Theorem_2_1_part1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  1 ≤ p.m →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        ∃ δu > 0, δu ≤ liminfInfValue D u ∧
          p.ν / p.μ * (liminfInfValue D u) ^ p.γ ≤
            liminfInfValue D v
/-- Raw version of the `StabilityNorms.initialContinuity` field, with the
distance functional exposed rather than hidden inside a package. -/
def InitialContinuityRaw
    (D : BoundedDomainData) (p : CM2Params)
    (xpSigmaDistance : ℝ → ℝ → (D.Point → ℝ) → (D.Point → ℝ) → ℝ)
    (uConst : ℝ) : Prop :=
  ∀ sigma pNorm eps, 1 / 2 < sigma → 1 < pNorm → 0 < eps →
    ∃ delta > 0, ∃ T0 > 0, ∃ T > T0,
      ∀ u₀ : D.Point → ℝ,
      ∀ u v uConstSol vConstSol : ℝ → D.Point → ℝ,
        PositiveInitialDatum D u₀ →
        PositiveInitialDatum D (fun _ : D.Point => uConst) →
        D.supNorm (fun x => u₀ x - uConst) ≤ delta →
        IsPaper2ClassicalSolution D p T u v →
        InitialTrace D u₀ u →
        IsPaper2ClassicalSolution D p T uConstSol vConstSol →
        InitialTrace D (fun _ : D.Point => uConst) uConstSol →
          xpSigmaDistance sigma pNorm (u T0) (uConstSol T0) ≤ eps
/-- Raw version of the former `StabilityNorms.sectorialLocalExponential`, with
the two distance functionals exposed. -/
def SectorialLocalExponentialRaw
    (D : BoundedDomainData) (p : CM2Params) (S : SpectralData)
    (c1Distance : (D.Point → ℝ) → (D.Point → ℝ) → ℝ)
    (xpSigmaDistance : ℝ → ℝ → (D.Point → ℝ) → (D.Point → ℝ) → ℝ) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable S p uStar vStar →
      ∃ eps > 0, ∃ C > 0, ∃ rate > 0,
        ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
          xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → D.Point → ℝ,
              IsPaper2GlobalClassicalSolution D p u v →
              InitialTrace D u₀ u →
                ∀ t, 0 ≤ t →
                  c1Distance (u t) (fun _ => uStar) +
                    c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)
/-- Explicit small-data Cauchy existence input in a sup-norm neighborhood. -/
def SmallDataGlobalExistence
    (D : BoundedDomainData) (p : CM2Params) (uStar delta : ℝ) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    SupCloseToConstant D u₀ uStar delta →
      ∃ u v : ℝ → D.Point → ℝ,
        IsPaper2GlobalClassicalSolution D p u v ∧
        InitialTrace D u₀ u
/-- Explicit small-data Cauchy existence input in the mass-constrained
neighborhood used by the local stability statement. -/
def MassConstrainedSmallDataGlobalExistence
    (D : BoundedDomainData) (p : CM2Params) (uStar delta : ℝ) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    SupCloseToConstant D u₀ uStar delta →
    D.integral u₀ = D.volume * uStar →
      ∃ u v : ℝ → D.Point → ℝ,
        IsPaper2GlobalClassicalSolution D p u v ∧
        InitialTrace D u₀ u
/-- Nonminimal exponential-upgrade branch of
`Paper3Constants.convergenceToExponential`, with the `C¹` distance and critical
threshold exposed. -/
def ConvergenceToExponentialNonminimalRaw
    (D : BoundedDomainData) (p : CM2Params)
    (c1Distance : (D.Point → ℝ) → (D.Point → ℝ) → ℝ)
    (chiCritical : ℝ → ℝ) : Prop :=
  1 ≤ p.m →
    ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      p.χ₀ < chiCritical eq.1 →
        ∀ u v : ℝ → D.Point → ℝ,
          PositiveGlobalBoundedSolution D p u v →
          UniformConvergesInSup D u eq.1 →
            ∃ C > 0, ∃ rate > 0, ∀ t, 0 ≤ t →
              c1Distance (u t) (fun _ => eq.1) +
                c1Distance (v t) (fun _ => eq.2) ≤
                  C * Real.exp (-rate * t)
def nonminimalGlobalStabilityCounterParams : CM2Params :=
  { N := 1
    hN := by norm_num
    α := 1
    γ := 1
    m := 1
    μ := 1
    ν := 1
    χ₀ := 0
    a := 1
    b := 1
    β := 0
    hα := by norm_num
    hγ := by norm_num
    hm := by norm_num
    hμ := by norm_num
    hν := by norm_num
    ha := by norm_num
    hb := by norm_num
    hβ := by norm_num }
/-- Raw version of the former `CompactnessData.upperEnvelopeMonotonicity`,
exposing the upper-envelope functional instead of hiding it inside a compactness
package. -/
def UpperEnvelopeMonotonicityRaw
    (D : BoundedDomainData) (p : CM2Params)
    (upperEnvelope : (D.Point → ℝ) → ℝ) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
      (p.χ₀ ≤ 0 → 0 < p.a → 0 < p.b →
        ∀ t₀, 0 < t₀ →
          (p.a / p.b) ^ (1 / p.α) < upperEnvelope (u t₀) →
          ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ →
            upperEnvelope (u t₂) ≤ upperEnvelope (u t₁)) ∧
      (p.χ₀ ≤ 0 → p.a = 0 → p.b = 0 →
        ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ →
          upperEnvelope (u t₂) ≤ upperEnvelope (u t₁))
/-- Raw version of the former `CompactnessData.timeTranslateCompactness`,
exposing the local convergence predicate instead of hiding it inside a
compactness package. -/
def TimeTranslateCompactnessRaw
    (D : BoundedDomainData) (p : CM2Params)
    (locallyConverges :
      (ℕ → ℝ → D.Point → ℝ) → (ℝ → D.Point → ℝ) → Prop) : Prop :=
  1 ≤ p.m → 0 < p.γ →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        ∀ times : ℕ → ℝ, Tendsto times atTop atTop →
          ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
          ∃ uInf vInf : ℝ → D.Point → ℝ,
            locallyConverges (fun n t x => u (t + times (subseq n)) x) uInf ∧
            locallyConverges (fun n t x => v (t + times (subseq n)) x) vInf ∧
            ∀ T > 0, IsPaper2ClassicalSolution D p T
              (fun t x => uInf (t - T / 2) x)
              (fun t x => vInf (t - T / 2) x)
/-- Raw version of the former `CompactnessData.neumannResolventGradientBound_exists`,
with the bound predicate exposed. -/
def NeumannResolventGradientBoundExistsRaw
    (D : BoundedDomainData)
    (neumannResolventGradientBound :
      (mu nu : ℝ) → (D.Point → ℝ) → ℝ → Prop) : Prop :=
  ∃ M0 > 0, ∀ mu nu : ℝ, ∀ f : D.Point → ℝ,
    0 < mu → 0 < nu →
      neumannResolventGradientBound mu nu f M0
def Theorem_2_1_part2 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ → p.m = 1 → 1 ≤ p.β →
    p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)) →
      ∀ u v : ℝ → D.Point → ℝ,
        PositiveGlobalBoundedSolution D p u v →
          let lowerU :=
            ((p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b) ^ (1 / p.α)
          lowerU ≤ liminfInfValue D u ∧
            p.ν / p.μ * lowerU ^ p.γ ≤ liminfInfValue D v
/-- Raw version of the former `Paper3Constants.uniformPersistencePart2`, with no
constants package. -/
def UniformPersistencePart2Raw
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ → p.m = 1 → 1 ≤ p.β →
    p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)) →
      ∀ u v : ℝ → D.Point → ℝ,
        PositiveGlobalBoundedSolution D p u v →
          let lowerU :=
            ((p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b) ^ (1 / p.α)
          lowerU ≤ liminfInfValue D u ∧
            p.ν / p.μ * lowerU ^ p.γ ≤ liminfInfValue D v
def Theorem_2_1_part3 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ → 1 < p.m → 1 ≤ p.β →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        let lowerU :=
          min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
            max (1 / (p.m - 1)) (1 / p.α)
        lowerU ≤ liminfInfValue D u ∧
          p.ν / p.μ * lowerU ^ p.γ ≤ liminfInfValue D v
/-- Raw version of the former `Paper3Constants.uniformPersistencePart3`, with no
constants package. -/
def UniformPersistencePart3Raw
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ → 1 < p.m → 1 ≤ p.β →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        let lowerU :=
          min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
            max (1 / (p.m - 1)) (1 / p.α)
        lowerU ≤ liminfInfValue D u ∧
          p.ν / p.μ * lowerU ^ p.γ ≤ liminfInfValue D v
/-- Parameters for the minimal-model lower-bound obstruction in Theorem 2.1(4).
The fake bounded-domain API still admits the positive constant solution
`u = v = 1`, but its `infValue` functional is identically zero. -/
def theorem21Part4CounterParams : CM2Params :=
  { N := 1
    hN := by norm_num
    α := 1
    γ := 1
    m := 1
    μ := 1
    ν := 1
    χ₀ := 1 / 4
    a := 0
    b := 0
    β := 1
    hα := by norm_num
    hγ := by norm_num
    hm := by norm_num
    hμ := by norm_num
    hν := by norm_num
    ha := by norm_num
    hb := by norm_num
    hβ := by norm_num }
/-- Raw version of the Lemma A.7 threshold comparisons, with the four strong
threshold functions and the critical threshold exposed instead of packaged as
fields of `Paper3Constants`. -/
def LemmaA7ThresholdComparisonsRaw
    (p : CM2Params)
    (chiCritical chiStrong1 chiStrong2 chiStrong3 chiStrong4 : ℝ → ℝ) :
    Prop :=
  0 ≤ p.β → 1 ≤ p.m →
    ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      (p.α + 1 ≥ 2 * p.γ →
        chiStrong1 eq.1 ≤ chiCritical eq.1) ∧
      (1 ≤ p.β → p.α + 1 ≥ 2 * p.γ →
        chiStrong2 eq.1 ≤ chiCritical eq.1) ∧
      (1 ≤ p.γ → p.α + 1 ≥ p.m + p.γ →
        chiStrong3 eq.1 ≤ chiCritical eq.1) ∧
      (1 ≤ p.β → 1 ≤ p.γ → p.α + 1 ≥ p.m + 2 * p.γ →
        chiStrong4 eq.1 ≤ chiCritical eq.1)
/-- Raw version of the Lemma A.8 minimal-model threshold comparisons, with the
minimal and critical threshold functions exposed. -/
def LemmaA8ThresholdComparisonsRaw
    (p : CM2Params)
    (chiCritical chiMinimal1 chiMinimal2 : ℝ → ℝ) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      (0 < p.γ → chiMinimal1 uStar ≤ chiCritical uStar) ∧
      (p.γ = 1 → chiMinimal2 uStar ≤ chiCritical uStar)
/-- Paper3 Theorem 2.5: global stability in the minimal model. -/
def Theorem_2_5
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (C : Paper3Constants D p) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      MinimalGlobalStabilityCondition D p C uStar →
        GloballyAsymptoticallyStableMinimal D p eq.1 eq.2 ∧
        ∃ A > 0, ∃ rate > 0,
          ∀ u v : ℝ → D.Point → ℝ,
            PositiveGlobalBoundedSolution D p u v →
            HasInitialMass D u uStar →
              ExponentialC1ConvergenceWith D N u v eq.1 eq.2 A rate
def Lemma_3_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
      UniformRegularityConclusion D p u v
def Lemma_3_2
    (D : BoundedDomainData) (p : CM2Params) (K : CompactnessData D) : Prop :=
  1 ≤ p.m → 0 < p.γ →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        TimeTranslateCompactnessConclusion D p K u v
def Lemma_3_3 (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D) : Prop :=
  ∀ uStar > 0, InitialContinuityConclusion D p N uStar
def Lemma_3_4
    (D : BoundedDomainData) (p : CM2Params) (K : CompactnessData D) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
      UpperEnvelopeMonotonicityConclusion D p K u
def Lemma_3_5
    (D : BoundedDomainData) (p : CM2Params) (C : Paper3Constants D p) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    0 < p.χ₀ → p.χ₀ < min (chiBeta p / 2) (Real.sqrt (chiBeta p)) →
      ∀ u v : ℝ → D.Point → ℝ,
        PositiveGlobalBoundedSolution D p u v →
          EventuallyUpperBoundMinimalConclusion D p C u
def Lemma_7_1 (D : BoundedDomainData) (K : CompactnessData D) : Prop :=
  ∃ M0 > 0, ∀ mu nu : ℝ, ∀ f : D.Point → ℝ,
    0 < mu → 0 < nu →
      K.neumannResolventGradientBound mu nu f M0
def Lemma_A_1
    (D : BoundedDomainData) (p : CM2Params) (S : SpectralData)
    (N : StabilityNorms D) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable S p uStar vStar →
      ∃ eps > 0, ∃ C > 0, ∃ rate > 0,
        ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
          N.xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → D.Point → ℝ,
              IsPaper2GlobalClassicalSolution D p u v →
              InitialTrace D u₀ u →
                ∀ t, 0 ≤ t →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)
def PowerDifferenceInequality
    (C alpha gamma uStar : ℝ) : Prop :=
  ∀ u > 0,
    (u ^ gamma - uStar ^ gamma) ^ 2 ≤
      C * uStar ^ (2 * gamma - alpha - 1) *
        ((u - uStar) * (u ^ alpha - uStar ^ alpha))
def Lemma_A_7
    (D : BoundedDomainData) (p : CM2Params)
    (C : Paper3Constants D p) : Prop :=
  0 ≤ p.β → 1 ≤ p.m →
    ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      (p.α + 1 ≥ 2 * p.γ →
        C.chiStrong1 eq.1 ≤ C.chiCritical eq.1) ∧
      (1 ≤ p.β → p.α + 1 ≥ 2 * p.γ →
        C.chiStrong2 eq.1 ≤ C.chiCritical eq.1) ∧
      (1 ≤ p.γ → p.α + 1 ≥ p.m + p.γ →
        C.chiStrong3 eq.1 ≤ C.chiCritical eq.1) ∧
      (1 ≤ p.β → 1 ≤ p.γ → p.α + 1 ≥ p.m + 2 * p.γ →
        C.chiStrong4 eq.1 ≤ C.chiCritical eq.1)
def Lemma_A_8
    (D : BoundedDomainData) (p : CM2Params)
    (C : Paper3Constants D p) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      (0 < p.γ → C.chiMinimal1 uStar ≤ C.chiCritical uStar) ∧
      (p.γ = 1 → C.chiMinimal2 uStar ≤ C.chiCritical uStar)
end
end Chemotaxis.Paper3
end


