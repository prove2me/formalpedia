-- Prove2me | Definitions.hex_38.hex_3f.Def_Chemotaxis_Paper1_WholeLineCauchyLeftTailTransfer
-- name    : Chemotaxis_Paper1_WholeLineCauchyLeftTailTransfer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:35.84509+00:00
-- url     : https://prove2.me/theorems/383f2f82-d207-58b7-980c-8fa7d8e1d6d1
-- title:
--   Uniform convergence to the left equilibrium in a moving frame
-- statement:
--   For a real speed $c$ and a real-valued trajectory $u$ on $\mathbb R\times\mathbb R$, the property is defined by
--   $$
--   \forall\varepsilon>0\quad\exists R,T\in\mathbb R\quad\forall t,z\in\mathbb R\quad (t\ge T\ \text{and}\ z\le-R)\ \Longrightarrow\ |u(t,z+ct)-1|<\varepsilon.
--   $$
--
--   The definition specifies convergence to the equilibrium $1$ uniformly over the entire left half-line in the moving frame after a common time threshold. The spatial cutoff and time threshold may both depend on the tolerance.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyLeftTailTransfer.lean, lines 18-21, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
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
import Mathlib.MeasureTheory.Function.L2Space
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
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
def UniformCoMovingLeftEquilibriumConvergence
    (c : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ R T : ℝ, ∀ t z : ℝ,
    T ≤ t → z ≤ -R → |coMovingPath c u t z - 1| < ε
end Chemotaxis.Paper1
end
end


