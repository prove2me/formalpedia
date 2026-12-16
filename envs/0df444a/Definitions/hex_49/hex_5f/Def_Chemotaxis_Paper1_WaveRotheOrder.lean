-- Prove2me | Definitions.hex_49.hex_5f.Def_Chemotaxis_Paper1_WaveRotheOrder
-- name    : Chemotaxis_Paper1_WaveRotheOrder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:27.98873+00:00
-- url     : https://prove2.me/theorems/495fc2cf-864d-5e11-b6e7-bccdfd3e28c5
-- title:
--   Reaction Increment on a Bounded Nonnegative Interval
-- statement:
--   Let $a\ge1$ and $M\ge0$. For $g_a(s)=s(1-s^a)$ and every $w,b\in[0,M]$,
--   $$
--   \bigl|g_a(b)-g_a(w)\bigr|\le\bigl(1+(a+1)M^a\bigr)|b-w|.
--   $$
--
--   The estimate bounds the absolute reaction increment by the separation of two admissible profile values.
-- source:
--   Chemotaxis/Paper1/WaveRotheOrder.lean, lines 25-34, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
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
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- **Reaction Lipschitz increment.**  On `[0,M]`, `|reaction(b) − reaction(w)| ≤
reactionLip a M · |b − w|`.  Direct from the committed `LipschitzOnWith`. -/
theorem reaction_increment_abs_le {a M : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M)
    {w b : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) M) (hb : b ∈ Set.Icc (0 : ℝ) M) :
    |reactionFun a b - reactionFun a w| ≤ reactionLip a M * |b - w| := by
  have hLip := reaction_lipschitz_on_Icc (a := a) (M := M) ha hM
  have hd := hLip.dist_le_mul b hb w hw
  rw [Real.dist_eq, Real.dist_eq] at hd
  rw [Real.coe_toNNReal _ (reactionLip_nonneg ha hM)] at hd
  exact hd
end Chemotaxis.Paper1
end
end


