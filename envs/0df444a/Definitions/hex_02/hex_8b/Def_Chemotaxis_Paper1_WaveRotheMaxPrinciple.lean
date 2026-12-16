-- Prove2me | Definitions.hex_02.hex_8b.Def_Chemotaxis_Paper1_WaveRotheMaxPrinciple
-- name    : Chemotaxis_Paper1_WaveRotheMaxPrinciple
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:01.8689+00:00
-- url     : https://prove2.me/theorems/028b87ab-765f-5605-9368-45a34d886cd9
-- title:
--   Implicit Euler Residual and Frozen Chemotactic Flux
-- statement:
--   For wave speed $c$, step size $h$, and profiles $u,W$ on $\mathbb R$, let $F_{c,u}(W)$ denote the travelling wave operator with chemotactic drift frozen at $u$. The implicit Euler operator and the chemotactic flux are defined by
--   $$
--   E_h(W)(x)=W(x)-hF_{c,u}(W)(x),\qquad Q_u(W)(x)=W(x)^mV_u'(x),
--   $$
--   where $V_u$ is the frozen elliptic response to $u$. The chemotactic term in $F_{c,u}(W)$ is $-\chi(Q_u(W))'$. The auxiliary residual identity states that if $\lambda>0$ and $E_{1/\lambda}(W)(x)=Z(x)$ for every $x\in\mathbb R$, then
--   $$
--   F_{c,u}(W)(x)=\lambda\bigl(W(x)-Z(x)\bigr)\qquad(x\in\mathbb R).
--   $$
--   If also $W(x)\le Z(x)$ for every $x\in\mathbb R$, then $F_{c,u}(W)(x)\le0$ for every $x\in\mathbb R$.
--
--   The residual identity converts pointwise descent in an implicit Euler step into the supersolution inequality for the frozen travelling wave operator.
-- source:
--   Chemotaxis/Paper1/WaveRotheMaxPrinciple.lean, lines 81-119, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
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
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- The paper implicit-Euler step operator, using the expanded paper operator
`paperWaveOperator` in the Euler residual. -/
def paperImplicitStepOp (p : CMParams) (c h : ℝ) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => W x - h * paperWaveOperator p c u W x
@[simp] theorem paperImplicitStepOp_apply
    (p : CMParams) (c h : ℝ) (u W : ℝ → ℝ) (x : ℝ) :
    paperImplicitStepOp p c h u W x =
      W x - h * paperWaveOperator p c u W x := rfl
/-- Solving the paper implicit step with `h = 1 / lam` identifies the paper
operator with the discrete descent residual. -/
theorem paperWaveOperator_eq_of_implicitStep
    (p : CMParams) (c lam : ℝ) {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x) :
    ∀ x, paperWaveOperator p c u W x = lam * (W x - Z x) := by
  intro x
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hx : W x - (1 / lam) * paperWaveOperator p c u W x = Z x := by
    simpa [paperImplicitStepOp_apply] using hstep x
  field_simp [hne] at hx
  linarith
/-- A descending paper implicit step is a paper super-solution. -/
theorem paperWaveOperator_nonpos_of_implicitStep_le
    (p : CMParams) (c lam : ℝ) {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x)
    (hle : ∀ x, W x ≤ Z x) :
    ∀ x, paperWaveOperator p c u W x ≤ 0 := by
  intro x
  rw [paperWaveOperator_eq_of_implicitStep p c lam hlam hstep x]
  exact mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr (hle x))
/-- The chemotaxis flux `Q_u(W) y = (W y)^m · V'(y)`, `V = frozenElliptic p u`, so
that the chemotaxis term of `F_u` is `−χ · (Q_u W)'`. -/
def chemFlux (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun y => (W y) ^ p.m * deriv (frozenElliptic p u) y
end Chemotaxis.Paper1
end
end


