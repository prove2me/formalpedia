-- Prove2me | Definitions.hex_a4.hex_56.Def_Chemotaxis_Paper1_WaveRotheTrunc
-- name    : Chemotaxis_Paper1_WaveRotheTrunc
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:28.04567+00:00
-- url     : https://prove2.me/theorems/a456b418-3291-5b4d-8468-96d7142e2052
-- title:
--   Interval Clamp and Globally Lipschitz Power Truncation
-- statement:
--   For real $M$ and $m$, define the clamp and the truncated power on $\mathbb R$ by
--   $$
--   C_M(s)=\max\{0,\min\{M,s\}\},\qquad P_{m,M}(s)=C_M(s)^m.
--   $$
--   The clamp is globally Lipschitz with constant $1$ for every $M\in\mathbb R$. If $M\ge0$, it maps all of $\mathbb R$ into $[0,M]$ and is the identity on $[0,M]$. If also $m\ge1$, the truncated power is globally Lipschitz with constant $mM^{m-1}$.
--
--   The clamp restricts the argument of the power to the admissible interval without changing it there. The truncated power gives a globally Lipschitz extension of the interval power under the stated restrictions.
-- source:
--   Chemotaxis/Paper1/WaveRotheTrunc.lean, lines 43-101, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
/-- Clamp a real to `[0,M]`: `clampIcc M s = max 0 (min M s)`. -/
def clampIcc (M s : ℝ) : ℝ := max 0 (min M s)
/-- The clamp is globally `LipschitzWith 1`. -/
theorem clampIcc_lipschitz (M : ℝ) : LipschitzWith 1 (clampIcc M) := by
  have hmin : LipschitzWith 1 (fun s : ℝ => min M s) :=
    LipschitzWith.const_min (LipschitzWith.id) M
  have hmax : LipschitzWith 1 (fun s : ℝ => max 0 (min M s)) :=
    LipschitzWith.const_max hmin 0
  exact hmax
/-- For `0 ≤ M`, the clamp lands in `[0,M]`. -/
theorem clampIcc_mem_Icc {M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    clampIcc M s ∈ Set.Icc (0 : ℝ) M := by
  unfold clampIcc
  constructor
  · exact le_max_left _ _
  · exact max_le hM (min_le_left _ _)
/-- The clamp maps `univ` into `[0,M]` (for `0 ≤ M`). -/
theorem clampIcc_mapsTo {M : ℝ} (hM : 0 ≤ M) :
    Set.MapsTo (clampIcc M) Set.univ (Set.Icc (0 : ℝ) M) :=
  fun s _ => clampIcc_mem_Icc hM s
/-- On `[0,M]` the clamp is the identity. -/
theorem clampIcc_eqOn_Icc {M : ℝ} (_hM : 0 ≤ M) :
    Set.EqOn (clampIcc M) id (Set.Icc (0 : ℝ) M) := by
  intro s hs
  rw [Set.mem_Icc] at hs
  obtain ⟨hs0, hsM⟩ := hs
  unfold clampIcc
  rw [min_eq_right hsM, max_eq_right hs0]
  rfl
/-- Globally-Lipschitz truncation of the power `s ↦ s^m`: clamp first. -/
def rpowTrunc (m M : ℝ) : ℝ → ℝ := fun s => (clampIcc M s) ^ m
/-- **Brick 2.** The power truncation is GLOBALLY `LipschitzWith`, with constant
`toNNReal (rpowLip m M)`. -/
theorem rpowTrunc_lipschitz {m M : ℝ} (hm : 1 ≤ m) (hM : 0 ≤ M) :
    LipschitzWith (Real.toNNReal (rpowLip m M)) (rpowTrunc m M) := by
  have hloc : LipschitzOnWith (Real.toNNReal (rpowLip m M)) (fun s => s ^ m)
      (Set.Icc 0 M) := rpow_m_lipschitz_on_Icc hm hM
  have hclamp : LipschitzOnWith 1 (clampIcc M) Set.univ :=
    (lipschitzOnWith_univ).mpr (clampIcc_lipschitz M)
  have hcomp : LipschitzOnWith (Real.toNNReal (rpowLip m M) * 1)
      ((fun s => s ^ m) ∘ clampIcc M) Set.univ :=
    hloc.comp hclamp (clampIcc_mapsTo hM)
  rw [mul_one] at hcomp
  rw [← lipschitzOnWith_univ]
  exact hcomp
end Chemotaxis.Paper1
end
end


