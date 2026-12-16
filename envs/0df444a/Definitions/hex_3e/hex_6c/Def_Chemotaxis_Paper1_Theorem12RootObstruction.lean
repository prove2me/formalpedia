-- Prove2me | Definitions.hex_3e.hex_6c.Def_Chemotaxis_Paper1_Theorem12RootObstruction
-- name    : Chemotaxis_Paper1_Theorem12RootObstruction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:25.816771+00:00
-- url     : https://prove2.me/theorems/3e6c5ce4-4fd6-5c80-82bd-f04ce10b5faf
-- title:
--   Quadratic error budgets and the corrected stability weight interval
-- statement:
--   For a parabolic–elliptic chemotaxis parameter set $(m,\alpha,\gamma,\chi)\in\mathbb R^4$ with $m,\alpha,\gamma\ge 1$, let $C\colon\mathbb R\to\mathbb R$ be a speed threshold function. For real speed $c$, weight $\eta$, and error parameters $A,B$, define the quadratic, its discriminant, its two root expressions, and the weight cap by
--   $$
--   Q(\eta)=\eta^2-(c-A)\eta+1+B,\qquad \Delta=(c-A)^2-4(1+B),\qquad r_\pm=\frac{c-A\pm\sqrt{\Delta}}{2},\qquad K=\frac{1}{1+|\chi|^{1/6}}.
--   $$
--   The real square root is taken to be zero on negative inputs. A stability budget consists of fixed $A,B\ge 0$ satisfying
--   $$
--   A+2\sqrt{1+B}\le C(\chi),\qquad \forall c\in\mathbb R,\quad c>C(\chi)\ \Longrightarrow\ r_-<K<r_+.
--   $$
--   The bundle also defines the final summand in the error estimate for real $\chi,\sigma,M,m,\gamma$ by
--   $$
--   \frac12|\chi|^{3\sigma}M^m\bigl(|\chi|^{2\sigma}+\gamma^2(1+|\chi|^\sigma)^2\bigr).
--   $$
--
--   The auxiliary facts state that $K>0$, that $Q(\eta)=(\eta-r_-)(\eta-r_+)$ for every real $\eta$ when $\Delta\ge 0$, and that $\Delta>0$ implies $r_-<r_+$. If $B\ge 0$ and $c>A+2\sqrt{1+B}$, then $\Delta>0$. For any positive real cap $k$ and $B\ge 0$, the stronger requirement $c>A+k+(1+B)/k$ gives $r_-<k<r_+$. In particular, fixed $A,B\ge 0$ form a stability budget if
--   $$
--   A+K+\frac{1+B}{K}\le C(\chi).
--   $$
--
--   The mathematical role is to separate the existence of distinct real roots from the placement of the prescribed cap. The discriminant threshold alone does not ensure that the cap lies between the roots. Evaluating the quadratic at the cap gives a single scalar threshold bound that, once the nonnegative error budgets are supplied, ensures a nonempty corrected weight interval $(r_-,K)$ for every $c>C(\chi)$.
--
--   See also Shen (arXiv 2605.04401v1), Theorem 1.2–1.3, PDF p. 8.
-- source:
--   Chemotaxis/Paper1/Theorem12RootObstruction.lean, lines 26-481, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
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
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The scalar coefficient on the right-hand side of (5.31), with the two
nonnegative error budgets exposed as parameters. -/
def weightQuadratic (c A B η : ℝ) : ℝ :=
  η ^ 2 - (c - A) * η + (1 + B)
def weightDiscriminant (c A B : ℝ) : ℝ :=
  (c - A) ^ 2 - 4 * (1 + B)
def weightRootMinus (c A B : ℝ) : ℝ :=
  ((c - A) - Real.sqrt (weightDiscriminant c A B)) / 2
def weightRootPlus (c A B : ℝ) : ℝ :=
  ((c - A) + Real.sqrt (weightDiscriminant c A B)) / 2
/-- The upper endpoint of the weight interval used in Paper 1, with the
paper's fixed exponent `sigma = 1 / 6`. -/
def stabilityWeightCap (p : CMParams) : ℝ :=
  1 / (1 + |p.χ| ^ (1 / 6 : ℝ))
theorem stabilityWeightCap_pos (p : CMParams) :
    0 < stabilityWeightCap p := by
  unfold stabilityWeightCap
  positivity
/-- Explicit algebraic data for the corrected (5.31) weight window.

The budgets are conclusions to be produced by the Section 5 estimates, not
assumptions built into a headline theorem.  `speed_le` makes the perturbed
quadratic have two real roots at every admitted speed, while `cap_between`
ensures that the corrected open interval is nonempty. -/
structure WaveStabilityBudget
    (p : CMParams) (cStarStar : ℝ → ℝ) where
  A : ℝ
  B : ℝ
  A_nonneg : 0 ≤ A
  B_nonneg : 0 ≤ B
  speed_le : A + 2 * Real.sqrt (1 + B) ≤ cStarStar p.χ
  cap_between : ∀ c : ℝ, cStarStar p.χ < c →
    weightRootMinus c A B < stabilityWeightCap p ∧
      stabilityWeightCap p < weightRootPlus c A B
theorem weightQuadratic_factor
    {c A B : ℝ} (hdisc : 0 ≤ weightDiscriminant c A B) (η : ℝ) :
    weightQuadratic c A B η =
      (η - weightRootMinus c A B) *
        (η - weightRootPlus c A B) := by
  have hsqrt :
      Real.sqrt (weightDiscriminant c A B) ^ 2 =
        weightDiscriminant c A B :=
    Real.sq_sqrt hdisc
  unfold weightQuadratic weightRootMinus weightRootPlus
    weightDiscriminant at *
  nlinarith
theorem weightDiscriminant_pos_of_speed
    {c A B : ℝ} (hB : 0 ≤ B)
    (hspeed : A + 2 * Real.sqrt (1 + B) < c) :
    0 < weightDiscriminant c A B := by
  have hbase : 0 ≤ 1 + B := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + B) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (1 + B) ^ 2 = 1 + B :=
    Real.sq_sqrt hbase
  unfold weightDiscriminant
  nlinarith [sq_nonneg (c - A - 2 * Real.sqrt (1 + B))]
theorem weightRootMinus_lt_rootPlus
    {c A B : ℝ} (hdisc : 0 < weightDiscriminant c A B) :
    weightRootMinus c A B < weightRootPlus c A B := by
  have hsqrt : 0 < Real.sqrt (weightDiscriminant c A B) :=
    Real.sqrt_pos.2 hdisc
  unfold weightRootMinus weightRootPlus
  linarith
/-- A positive cap lies strictly between the two roots once the speed exceeds
the exact value obtained by evaluating the quadratic at that cap.

This is stronger than the discriminant-only threshold
`A + 2 * sqrt (1 + B)`: the latter merely creates two real roots and does not
by itself put a prescribed weight cap between them. -/
theorem weight_cap_between_roots_of_speed
    {c A B cap : ℝ}
    (hB : 0 ≤ B) (hcap : 0 < cap)
    (hspeed : A + cap + (1 + B) / cap < c) :
    weightRootMinus c A B < cap ∧
      cap < weightRootPlus c A B := by
  have hbase : 0 ≤ 1 + B := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + B) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (1 + B) ^ 2 = 1 + B :=
    Real.sq_sqrt hbase
  have hamgm :
      2 * Real.sqrt (1 + B) ≤ cap + (1 + B) / cap := by
    have htmp :
        2 * Real.sqrt (1 + B) - cap ≤ (1 + B) / cap := by
      rw [le_div_iff₀ hcap]
      nlinarith [sq_nonneg (cap - Real.sqrt (1 + B))]
    linarith
  have hdisc : 0 < weightDiscriminant c A B :=
    weightDiscriminant_pos_of_speed hB (by linarith)
  have hroots :
      weightRootMinus c A B < weightRootPlus c A B :=
    weightRootMinus_lt_rootPlus hdisc
  have hq : weightQuadratic c A B cap < 0 := by
    have hdiv : (1 + B) / cap < c - A - cap := by linarith
    have hscaled := (div_lt_iff₀ hcap).mp hdiv
    unfold weightQuadratic
    nlinarith
  have hfactor :
      (cap - weightRootMinus c A B) *
          (cap - weightRootPlus c A B) < 0 := by
    rw [← weightQuadratic_factor hdisc.le]
    exact hq
  constructor
  · by_contra hnot
    have hleft : cap - weightRootMinus c A B ≤ 0 :=
      sub_nonpos.mpr (le_of_not_gt hnot)
    have hright : cap - weightRootPlus c A B ≤ 0 := by
      have : cap < weightRootPlus c A B :=
        (le_of_not_gt hnot).trans_lt hroots
      linarith
    have : 0 ≤
        (cap - weightRootMinus c A B) *
          (cap - weightRootPlus c A B) :=
      mul_nonneg_of_nonpos_of_nonpos hleft hright
    linarith
  · by_contra hnot
    have hright : 0 ≤ cap - weightRootPlus c A B :=
      sub_nonneg.mpr (le_of_not_gt hnot)
    have hleft : 0 ≤ cap - weightRootMinus c A B := by
      have : weightRootMinus c A B < cap :=
        hroots.trans_le (le_of_not_gt hnot)
      linarith
    have : 0 ≤
        (cap - weightRootMinus c A B) *
          (cap - weightRootPlus c A B) :=
      mul_nonneg hleft hright
    linarith
/-- The exact cap-evaluation threshold constructs the scalar stability
budget.  Consequently, the corrected root window is not an extra analytic
assumption: after concrete nonnegative budgets `A,B` are supplied, it reduces
to this one scalar lower bound on the speed threshold. -/
def waveStabilityBudget_of_cap_threshold
    {p : CMParams} {cStarStar : ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hthreshold :
      A + stabilityWeightCap p +
          (1 + B) / stabilityWeightCap p ≤ cStarStar p.χ) :
    WaveStabilityBudget p cStarStar := by
  have hcap : 0 < stabilityWeightCap p := stabilityWeightCap_pos p
  have hbase : 0 ≤ 1 + B := by linarith
  have hsqrt_sq : Real.sqrt (1 + B) ^ 2 = 1 + B :=
    Real.sq_sqrt hbase
  have hamgm :
      2 * Real.sqrt (1 + B) ≤
        stabilityWeightCap p + (1 + B) / stabilityWeightCap p := by
    have htmp :
        2 * Real.sqrt (1 + B) - stabilityWeightCap p ≤
          (1 + B) / stabilityWeightCap p := by
      rw [le_div_iff₀ hcap]
      nlinarith [sq_nonneg (stabilityWeightCap p - Real.sqrt (1 + B))]
    linarith
  refine
    { A := A
      B := B
      A_nonneg := hA
      B_nonneg := hB
      speed_le := by linarith
      cap_between := ?_ }
  intro c hc
  exact weight_cap_between_roots_of_speed hB hcap
    (lt_of_le_of_lt hthreshold hc)
/-- The final summand displayed in (5.33).  It is enough by itself to
certify that the paper's `D''` budget is strictly positive away from
`χ = 0`. -/
def energyVisiblePositiveTerm
    (χ sigma M m gamma : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |χ| ^ (3 * sigma) * M ^ m *
    (|χ| ^ (2 * sigma) + gamma ^ 2 * (1 + |χ| ^ sigma) ^ 2)
end Chemotaxis.Paper1
end
end


