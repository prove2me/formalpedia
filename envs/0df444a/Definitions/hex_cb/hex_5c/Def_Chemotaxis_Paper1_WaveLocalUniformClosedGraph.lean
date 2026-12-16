-- Prove2me | Definitions.hex_cb.hex_5c.Def_Chemotaxis_Paper1_WaveLocalUniformClosedGraph
-- name    : Chemotaxis_Paper1_WaveLocalUniformClosedGraph
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:43:57.883109+00:00
-- url     : https://prove2.me/theorems/cb5c5910-24a6-5d44-851a-d0c183101fc4
-- title:
--   Sequential closedness of the graph in local uniform convergence
-- statement:
--   Let $\mathcal T$ be a class of real-valued functions on $\mathbb R$ and let $T$ map such functions to real-valued functions on $\mathbb R$. The definition requires that for every sequence $(u_n)_{n\in\mathbb N}$ and every pair $u,V$, if $u_n\in\mathcal T$ for every $n$, $u,V\in\mathcal T$, and both indicated limits are uniform on each compact subset of $\mathbb R$, then
--   $$
--   u_n\longrightarrow u,\qquad T(u_n)\longrightarrow V\qquad\Longrightarrow\qquad T(u)=V.
--   $$
--   The sequence used in this condition may itself be a reindexed subsequence.
--
--   The condition identifies a locally uniform image limit once convergence has been obtained. It does not assert existence of such a limit or of a convergent subsequence.
-- source:
--   Chemotaxis/Paper1/WaveLocalUniformClosedGraph.lean, lines 9-17, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Sequential closed graph for a map on a local-uniform trap.  The output
limit is allowed to be obtained only after subsequence extraction. -/
def LocalUniformSequentialClosedGraphOn
    (trap : (ℝ → ℝ) → Prop) (Tmap : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (seq : ℕ → ℝ → ℝ) (u V : ℝ → ℝ),
    (∀ n, trap (seq n)) → trap u → trap V →
      LocallyUniformConverges seq u →
      LocallyUniformConverges (fun n => Tmap (seq n)) V →
        V = Tmap u
end Chemotaxis.Paper1
end
end


