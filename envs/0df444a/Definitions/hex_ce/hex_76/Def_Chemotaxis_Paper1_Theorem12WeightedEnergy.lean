-- Prove2me | Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
-- name    : Chemotaxis_Paper1_Theorem12WeightedEnergy
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:43.992239+00:00
-- url     : https://prove2.me/theorems/ce76ecf6-8b8e-59c3-b571-5e002f7e1b23
-- title:
--   Weighted perturbations and scalar energy coefficients
-- statement:
--   In the moving coordinate $x\in\mathbb R$, let $u,v$ denote the population and signal and let $U,S$ denote their wave profiles. The weighted perturbations $W,Z$ and the population half-energy are defined by
--   $$
--   W=e^{\eta x}(u-U),\qquad Z=e^{\eta x}(v-S),\qquad E(t)=\frac12\int_{\mathbb R}W(t,x)^2\,dx.
--   $$
--   The formal first spatial fields are $W_x=\eta W+e^{\eta x}(u_x-U')$ and $Z_x=\eta Z+e^{\eta x}(v_x-S')$. The formal second population field is $W_{xx}=\eta^2W+2\eta e^{\eta x}(u_x-U')+e^{\eta x}(u_{xx}-U'')$. A supplied moving-frame time field is weighted by $e^{\eta x}$. In laboratory variables the material time field is $\partial_tu_{\mathrm{lab}}(t,x+ct)+c\,\partial_xu_{\mathrm{lab}}(t,x+ct)$, with the first derivative taken at fixed laboratory position. Two auxiliary statements relate this field to the population equation for classical solutions and to the actual moving-frame time derivative when the laboratory field is jointly differentiable with the indicated time and space partial derivatives.
--
--   With $a_\beta$ the population power divided difference and $b_j$ the chemotactic coefficients, the coefficient of $W^2$ in the remainder density is
--   $$
--   J=\eta^2-c\eta+1-a_{1+\alpha}-\chi\bigl(va_m-a_{m+\gamma}-\eta b_1+b_2\bigr).
--   $$
--   The remainder density combines $-\chi b_1W_xW$, $JW^2$, $-\chi b_3Z_xW$, and a fourth term proportional to $ZW$ whose full coefficient is not supplied. For scalar bounds $B_1,B_2,B_3,B_4$ and a population ceiling $M$, the coefficient after the pointwise Young estimates is
--   $$
--   Q_0=\eta^2-c\eta+1+|\chi|\bigl((2m+\gamma)M^{m+\gamma-1}+\eta B_1+B_2\bigr)+\frac{|\chi|^2B_1^2}{2}+\frac{|\chi|B_3}{2}+\frac{|\chi|(\eta B_3+B_4)}{2}.
--   $$
--   Inserting the weighted squared-norm factors $R_0,R_1$ for the signal and its first spatial derivative adds $|\chi|B_3R_1/2+|\chi|(\eta B_3+B_4)R_0/2$ to $Q_0$. The factors and the common upper bound for $1+R_0$ and $1+R_1$ on the admissible weight interval are
--   $$
--   R_0=\frac{\gamma^2 M^{2(\gamma-1)}}{(1-\eta)^2},\qquad R_1=\frac{\gamma^2 M^{2(\gamma-1)}}{1-\eta^2},\qquad K=1+\gamma^2 M^{2(\gamma-1)}\frac{(1+\rho)^2}{\rho^2},\qquad \rho=|\chi|^{1/6}.
--   $$
--   The linear and constant error budgets defined using $K$ are
--   $$
--   A=|\chi|B_1+\frac{|\chi|B_3K}{2},\qquad B=|\chi|\bigl((2m+\gamma)M^{m+\gamma-1}+B_2\bigr)+\frac{|\chi|^2B_1^2}{2}+\frac{|\chi|(B_3+B_4)K}{2}.
--   $$
--
--   These objects separate the population energy from the lower-order chemotactic and signal contributions and specify how the weighted elliptic bounds enter the coefficients of the scalar stability quadratic.
-- source:
--   Chemotaxis/Paper1/Theorem12WeightedEnergy.lean, lines 27-1057, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
import Definitions.hex_a5.hex_3a.Def_Chemotaxis_Paper1_Theorem12MeanCoefficients
import Definitions.hex_92.hex_cb.Def_Chemotaxis_Paper1_Theorem12Section5Budgets
import Definitions.hex_8e.hex_37.Def_Chemotaxis_Paper1_WholeLineEnergyTimeLeibnizPDE
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The corrected scalar coefficient multiplying the squared population
perturbation in (5.19). -/
def correctedJ2Coefficient
    (p : CMParams) (η c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  η ^ 2 - c * η + 1 - meanA (1 + p.α) u U t x -
    p.χ *
      (correctedChemZeroCoefficient p u v U t x -
        η * fluxB1 p u v t x + fluxB2 p u v U t x)
/-- The four lower-order densities in the corrected weighted population
equation, before whole-line integration. -/
def correctedRemainderDensity
    (p : CMParams) (η c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U W Wx V Vx : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -p.χ * fluxB1 p u v t x * Wx x * W x +
    correctedJ2Coefficient p η c u v U t x * (W x) ^ 2 -
    p.χ * fluxB3 p U x * Vx x * W x +
    p.χ * (η * fluxB3 p U x - fluxB4 p U x) * V x * W x
/-- The exact scalar coefficient obtained after applying the four pointwise
Young estimates but before using the weighted resolver bounds. -/
def rawW2Coefficient
    (p : CMParams) (η c M B1 B2 B3 B4 : ℝ) : ℝ :=
  η ^ 2 - c * η + 1 +
    |p.χ| * ((2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) + η * B1 + B2) +
    (1 / 2 : ℝ) * |p.χ| ^ 2 * B1 ^ 2 +
    |p.χ| * B3 / 2 + |p.χ| * (η * B3 + B4) / 2
/-- The material derivative in the frame `z = x - c t`, written as the
fixed-space laboratory time derivative plus the transport term. -/
def coMovingMaterialTime
    (c : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u s (x + c * t)) t +
    c * deriv (coMovingPath c u t) x
/-- A classical laboratory solution satisfies the population equation in the
co-moving frame when its time derivative is interpreted as the material
derivative above.  This step uses only the already-proved fixed-translation
invariance of `IsClassicalSolution`; the diagonal time chain rule is stated
separately below. -/
theorem coMovingMaterialPDE_of_classical
    (p : CMParams) {T c t x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T) :
    coMovingMaterialTime c u t x =
      iteratedDeriv 2 (coMovingPath c u t) x +
        c * deriv (coMovingPath c u t) x -
        p.χ * deriv
          (fun y => (coMovingPath c u t y) ^ p.m *
            deriv (coMovingPath c v t) y) x +
        coMovingPath c u t x *
          (1 - (coMovingPath c u t x) ^ p.α) := by
  have hpde := (hsol.shift_space (c * t)).pde_u t x ht0 htT
  unfold coMovingMaterialTime coMovingPath
  linarith
/-- Joint differentiability turns the material field into the genuine time
derivative of the moving-frame slice.  This is the precise extra regularity
missing from the minimal `IsClassicalSolution` record. -/
theorem coMovingPath_hasDerivAt_of_joint
    {c t x : ℝ} {u : ℝ → ℝ → ℝ}
    (hjoint : HasFDerivAt
      (fun q : ℝ × ℝ => u q.1 q.2)
      (deriv (fun s => u s (x + c * t)) t •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (u t) (x + c * t) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, x + c * t)) :
    HasDerivAt (fun s => coMovingPath c u s x)
      (coMovingMaterialTime c u t x) t := by
  let A := deriv (fun s => u s (x + c * t)) t
  let B := deriv (u t) (x + c * t)
  have hc :
      HasDerivAt (fun s : ℝ => ((s, x + c * s) : ℝ × ℝ)) (1, c) t := by
    have h₁ : HasDerivAt (fun s : ℝ => s) 1 t := by
      have hsimpa := hasDerivAt_id t
      exact hsimpa
    have h₂ : HasDerivAt (fun s : ℝ => x + c * s) c t := by
      simpa [add_comm] using (hasDerivAt_id t).const_mul c |>.const_add x
    exact h₁.prodMk h₂
  have hcomp := hjoint.comp_hasDerivAt
    (f := fun s : ℝ => ((s, x + c * s) : ℝ × ℝ)) (x := t) hc
  have hspace_shift :
      deriv (coMovingPath c u t) x = B := by
    exact deriv_comp_add_const (u t) (c * t) x
  change HasDerivAt (fun s => u s (x + c * s))
    (deriv (fun s => u s (x + c * t)) t +
      c * deriv (fun z => u t (z + c * t)) x) t
  have hspace_shift' :
      deriv (fun z => u t (z + c * t)) x = B := by
    have hsimpa := hspace_shift
    exact hsimpa
  rw [hspace_shift']
  convert hcomp using 1 <;> (try rfl)
  simp [B, 
    ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  ring
/-- Exponentially weighted population perturbation in an already co-moving
spatial coordinate. -/
def weightedPopulation
    (η : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (η * x) * (u t x - U x)
/-- Its formal first spatial derivative, written using the derivatives of the
unweighted fields. -/
def weightedPopulationX
    (η : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  η * weightedPopulation η u U t x +
    Real.exp (η * x) * (deriv (u t) x - deriv U x)
/-- Its formal second spatial derivative. -/
def weightedPopulationXX
    (η : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  η ^ 2 * weightedPopulation η u U t x +
    2 * η * Real.exp (η * x) * (deriv (u t) x - deriv U x) +
    Real.exp (η * x) *
      (iteratedDeriv 2 (u t) x - iteratedDeriv 2 U x)
/-- Exponentially weighted signal perturbation. -/
def weightedSignal
    (η : ℝ) (v : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (η * x) * (v t x - V x)
/-- Its formal first spatial derivative. -/
def weightedSignalX
    (η : ℝ) (v : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (t x : ℝ) : ℝ :=
  η * weightedSignal η v V t x +
    Real.exp (η * x) * (deriv (v t) x - deriv V x)
/-- Weighted material-time density for a supplied co-moving time field
`ut`. -/
def weightedPopulationT
    (η : ℝ) (ut : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (η * x) * ut t x
/-- The actual half of the weighted co-moving population energy used in
Section 5. -/
def weightedHalfEnergy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  Chemotaxis.Paper1.wholeLineHalfEnergy
    (weightedPopulation η (coMovingPath c u) U) t
/-- The scalar coefficient after substituting abstract weighted `L²` bounds
for the signal perturbation and its first derivative. -/
def resolvedW2Coefficient
    (p : CMParams) (η c M B1 B2 B3 B4 RV RVx : ℝ) : ℝ :=
  rawW2Coefficient p η c M B1 B2 B3 B4 +
    (|p.χ| * B3 / 2) * RVx +
    (|p.χ| * (η * B3 + B4) / 2) * RV
/-- Corrected coefficient of `η` in (5.31), expressed using a common upper
bound `K` for `1 + RV` and `1 + RVx`. -/
def weightCorrectedAFromBounds
    (p : CMParams) (B1 B3 K : ℝ) : ℝ :=
  |p.χ| * B1 + |p.χ| * B3 / 2 * K
/-- Corrected constant coefficient in (5.31).  In particular the `J₁`
contribution is `|χ|² B1² / 2`; the printed (5.33) loses one factor of
`B1`. -/
def weightCorrectedBFromBounds
    (p : CMParams) (M B1 B2 B3 B4 K : ℝ) : ℝ :=
  |p.χ| * ((2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) + B2) +
    (1 / 2 : ℝ) * |p.χ| ^ 2 * B1 ^ 2 +
    |p.χ| * B3 / 2 * K + |p.χ| * B4 / 2 * K
/-- The `V` factor exported by Lemma 5.3. -/
def weightedResolverVFactor
    (p : CMParams) (M η : ℝ) : ℝ :=
  p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - η) ^ 2
/-- The `Vₓ` factor exported by Lemma 5.3. -/
def weightedResolverVxFactor
    (p : CMParams) (M η : ℝ) : ℝ :=
  p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - η ^ 2)
/-- A common upper bound for `1 + RV` and `1 + RVx` throughout the
admissible weight interval.  The factor `M^(2(γ-1))`, absent from the
printed (5.29)--(5.30), is required by Lemma 5.3. -/
def correctedResolverCapFactor
    (p : CMParams) (M : ℝ) : ℝ :=
  let x := |p.χ| ^ waveSigma
  1 + p.γ ^ 2 * M ^ (2 * (p.γ - 1)) * (1 + x) ^ 2 / x ^ 2
end Chemotaxis.Paper1
end
end


