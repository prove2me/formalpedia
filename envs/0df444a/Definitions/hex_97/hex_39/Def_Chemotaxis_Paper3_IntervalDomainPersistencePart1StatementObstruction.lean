-- Prove2me | Definitions.hex_97.hex_39.Def_Chemotaxis_Paper3_IntervalDomainPersistencePart1StatementObstruction
-- name    : Chemotaxis_Paper3_IntervalDomainPersistencePart1StatementObstruction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:47.45534+00:00
-- url     : https://prove2.me/theorems/9739a78a-5b63-5332-b1e6-d6821e9d15fb
-- title:
--   Restricted Uniform Persistence and an Auxiliary Pure-Decay Regime
-- statement:
--   On a smooth bounded Neumann domain $\Omega$ in dimension $N\ge 1$, this bundle defines a corrected persistence statement and an auxiliary pure-decay parameter choice. The parameters satisfy $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$, with $\chi_0\in\mathbb R$. The corrected statement restricts the printed result to the two regimes $a=b=0$ and $a>0$ with $b>0$, and requires $m\ge 1$.
--
--   For every pair $u,v$ in the solution class, the pair has the prescribed classical regularity on each finite time interval $(0,T)$ with $T>0$. Throughout each such interval, $u>0$ and $v\ge 0$ on $\overline\Omega$. In the interior the equations are $u_t=\Delta u-\chi_0\mathcal D(u,v)+u(a-bu^\alpha)$ and $0=\Delta v-\mu v+\nu u^\gamma$, where $\mathcal D$ is the prescribed chemotactic divergence for the chosen parameters. Both normal derivatives vanish on $\partial\Omega$. The spatial supremum norm of $u(t,\cdot)$ is bounded by some constant for all sufficiently large $t$. The positivity requirement is pointwise and does not impose a separate positive spatial lower bound at each time.
--
--   Let $I_\Omega$ denote the prescribed spatial infimum functional and write $L(w)=\liminf_{t\to\infty}I_\Omega(w(t,\cdot))$. Under the stated parameter restrictions, for every pair in this class there exists a constant $\delta_u$ such that
--   $$
--   0<\delta_u\le L(u),\qquad \frac{\nu}{\mu}L(u)^\gamma\le L(v).
--   $$
--   The auxiliary parameter choice is $N=1$, $\alpha=\gamma=m=\mu=\nu=b=\beta=1$, and $\chi_0=a=0$. On spatially constant profiles the equations then reduce to $u'=-u^2$ and $v=u$.
--
--   The corrected statement specifies a positive asymptotic lower bound for the population and a corresponding lower bound for the chemical concentration in terms of the population's limiting spatial infimum value. The auxiliary reduction identifies the pure-decay case $a=0<b$ outside the corrected scope.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.1(1), PDF p. 10.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistencePart1StatementObstruction.lean, lines 23-56, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Filter Topology Set
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- Paper-faithful correction of Theorem 2.1(1), restricted to the two
parameter regimes actually covered by Section 4.1 of the paper. -/
def Theorem_2_1_part1_corrected
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ((p.a = 0 ∧ p.b = 0) ∨ (0 < p.a ∧ 0 < p.b)) →
    1 ≤ p.m →
      ∀ u v : ℝ → D.Point → ℝ,
        PositiveGlobalBoundedSolution D p u v →
          ∃ δu > 0, δu ≤ liminfInfValue D u ∧
            p.ν / p.μ * (liminfInfValue D u) ^ p.γ ≤
              liminfInfValue D v
/-- Concrete pure-decay parameters: the PDE reduces on spatially constant
profiles to `u' = -u²`, with `v = u`. -/
def theorem21Part1DecayParams : CM2Params where
  N := 1
  hN := by norm_num
  α := 1
  hα := by norm_num
  γ := 1
  hγ := by norm_num
  m := 1
  hm := by norm_num
  μ := 1
  hμ := by norm_num
  ν := 1
  hν := by norm_num
  χ₀ := 0
  a := 0
  ha := by norm_num
  b := 1
  hb := by norm_num
  β := 1
  hβ := by norm_num
end
end Chemotaxis.Paper3
end


