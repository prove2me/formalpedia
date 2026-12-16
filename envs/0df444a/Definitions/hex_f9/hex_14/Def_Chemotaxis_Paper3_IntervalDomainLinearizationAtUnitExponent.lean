-- Prove2me | Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
-- name    : Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:32.255815+00:00
-- url     : https://prove2.me/theorems/f91448ab-7257-5e77-a27b-deafe7f69128
-- title:
--   Agreement of the Interval Models at Unit Mobility Exponent
-- statement:
--   For $m=1$, the general-mobility chemotactic divergence agrees pointwise with its linear-mobility counterpart for every pair of real profiles $u,v$ on $[0,1]$.
--
--   $$
--   \mathcal D_m[u,v](x)=\mathcal D_1[u,v](x)\qquad(x\in[0,1],\ m=1).
--   $$
--
--   This equality transfers a classical solution of the linear-mobility interval formulation to the general-mobility formulation at $m=1$, with the same interval conditions.
-- source:
--   Chemotaxis/Paper3/IntervalDomainLinearizationAtUnitExponent.lean, lines 20-75, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
noncomputable section
/-- The paper-faithful chemotaxis divergence reduces to the legacy divergence
when `m = 1`. -/
theorem intervalDomainChemotaxisDivM_eq_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1)
    (u v : intervalDomainPoint → ℝ) (x : intervalDomainPoint) :
    intervalDomainChemotaxisDivM p u v x =
      intervalDomainChemotaxisDiv p u v x := by
  unfold intervalDomainChemotaxisDivM intervalDomainChemotaxisDiv
  congr 1
  funext y
  rw [hm, Real.rpow_one]
/-- A legacy interval classical solution is a faithful `intervalDomainM`
classical solution on the explicit `m=1` slice.  All domain fields coincide
definitionally except the chemotaxis divergence, handled by
`intervalDomainChemotaxisDivM_eq_of_m_eq_one`. -/
theorem isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1) {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomain p T u v) :
    Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomainM p T u v := by
  open Chemotaxis.Paper2 in
  refine IsPaper2ClassicalSolution.of_components
    hsol.T_pos ?_ ?_ ?_ ?_ ?_ ?_
  · exact hsol.regularity
  · intro t x ht0 htT
    exact hsol.u_pos_prime ht0 htT
  · intro t x ht0 htT
    exact hsol.v_nonneg ht0 htT
  · intro t x ht0 htT hx
    have h := hsol.pde_u ht0 htT hx
    change
      intervalDomain.timeDeriv u t x =
        intervalDomain.laplacian (u t) x -
          p.χ₀ * intervalDomain.chemotaxisDiv p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α) at h
    change
      intervalDomainM.timeDeriv u t x =
        intervalDomainM.laplacian (u t) x -
          p.χ₀ * intervalDomainM.chemotaxisDiv p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α)
    change
      deriv (fun s : ℝ => u s x) t =
        intervalDomainLaplacian (u t) x -
          p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α)
    rw [intervalDomainChemotaxisDivM_eq_of_m_eq_one p hm (u t) (v t) x]
    exact h
  · intro t x ht0 htT hx
    exact hsol.pde_v ht0 htT hx
  · intro t x ht0 htT hx
    exact hsol.neumann ht0 htT hx
end
end Chemotaxis.Paper3
end


