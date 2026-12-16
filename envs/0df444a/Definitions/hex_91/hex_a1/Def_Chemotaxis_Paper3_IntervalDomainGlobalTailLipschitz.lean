-- Prove2me | Definitions.hex_91.hex_a1.Def_Chemotaxis_Paper3_IntervalDomainGlobalTailLipschitz
-- name    : Chemotaxis_Paper3_IntervalDomainGlobalTailLipschitz
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:59:42.124348+00:00
-- url     : https://prove2.me/theorems/91a1db76-be2b-5014-b103-df3693732003
-- title:
--   Mild formulation on a restarted tail window
-- statement:
--   For $m=1$, the construction takes a global classical solution $(u,v)$ on the unit interval, a restart time $a>0$, a window length $h>0$, and a ceiling $M>0$. The tail bound is
--   $$
--   \|u(t)\|_\infty\le M\qquad\text{for every }t\ge a.
--   $$
--   The time translation $s\mapsto a+s$ describes the trajectory on $0\le s\le h$ in the conjugate mild formulation with the same ceiling. An auxiliary fact states that $|f(x)|\le\|f\|_\infty$ at every point of the interval whenever the range of $|f|$ is bounded above. The supplied excerpt does not display the rest of the restart hypotheses.
--
--   The construction transfers the tail ceiling to a fixed physical restart window so that the mild formulation can be used there without increasing the bound.
-- source:
--   Chemotaxis/Paper3/IntervalDomainGlobalTailLipschitz.lean, lines 31-114, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b7.hex_c0.Def_Chemotaxis_Paper2_IntervalConjugatePicard
import Definitions.hex_b9.hex_8c.Def_Chemotaxis_Paper3_IntervalDomainClassicalRestartPointwise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalConjugatePicard
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem abs_le_supNorm_of_bddAbove
    {f : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomainPoint ↦ |f x|)))
    (x : intervalDomainPoint) :
    |f x| ≤ intervalDomain.supNorm f := by
  change |f x| ≤ intervalDomainSupNorm f
  unfold intervalDomainSupNorm
  exact le_csSup hbdd ⟨x, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A fixed physical restart window of a tail-bounded global orbit is a
conjugate mild solution with the same uniform ceiling. -/
def intervalDomain_tailRestartMildData
    (p : CM2Params) (hm : p.m = 1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    {a h M : ℝ} (ha : 0 < a) (hh : 0 < h) (hM : 0 < M)
    (hub : ∀ t, a ≤ t → intervalDomain.supNorm (u t) ≤ M) :
    ConjugateMildSolutionData p (u a) := by
  let H : ℝ := a + h + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have hahH : a + h < H := by dsimp [H]; linarith
  have hsol := hglobal H hH
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  let w := intervalDomainRestartTrajectory a h u
  refine
    { T := h
      hT := hh
      M := M
      hM := hM
      u := w
      hmild := ?_
      hbound := ?_
      hnonneg := ?_
      hpos := ?_
      hcont := ?_
      hmeas := ?_ }
  · intro r hr0 hrh x
    have hpoint := intervalDomain_classical_bform_restart_pointwise
      hsol hm ha hh.le hahH hr0 hrh x
    have hrmem : r ∈ Set.Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun
        (intervalDomainRestartTrajectory_eq
          (a := a) (h := h) (u := u) hrmem) x
    rw [hw]
    exact hpoint
  · intro r hr0 hrh x
    have hrmem : r ∈ Set.Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have ht : a + r ∈ Set.Ioo (0 : ℝ) H := by
      constructor
      · linarith
      · exact lt_of_le_of_lt (by linarith) hahH
    have hbdd : BddAbove
        (Set.range (fun y : intervalDomainPoint ↦ |u (a + r) y|)) :=
      Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove hsolM ht
    have hpoint := abs_le_supNorm_of_bddAbove hbdd x
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun
        (intervalDomainRestartTrajectory_eq
          (a := a) (h := h) (u := u) hrmem) x
    rw [hw]
    exact hpoint.trans (hub (a + r) (by linarith))
  · intro r hr0 hrh x
    have hrmem : r ∈ Set.Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun
        (intervalDomainRestartTrajectory_eq
          (a := a) (h := h) (u := u) hrmem) x
    rw [hw]
    exact (hsol.u_pos_prime (by linarith) (lt_of_le_of_lt (by linarith) hahH)).le
  · intro r hr0 hrh x
    have hrmem : r ∈ Set.Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun
        (intervalDomainRestartTrajectory_eq
          (a := a) (h := h) (u := u) hrmem) x
    rw [hw]
    exact hsol.u_pos_prime (by linarith) (lt_of_le_of_lt (by linarith) hahH)
  · simpa [w] using
      intervalDomainRestartTrajectory_hasContinuousSlices
        hsolM ha hh.le hahH
  · simpa [w] using
      intervalDomainRestartTrajectory_hasJointMeasurability
        hsolM ha hh.le hahH
end
end Chemotaxis.Paper3
end


