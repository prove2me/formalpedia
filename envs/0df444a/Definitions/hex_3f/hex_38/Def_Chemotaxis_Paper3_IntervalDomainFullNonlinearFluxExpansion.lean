-- Prove2me | Definitions.hex_3f.hex_38.Def_Chemotaxis_Paper3_IntervalDomainFullNonlinearFluxExpansion
-- name    : Chemotaxis_Paper3_IntervalDomainFullNonlinearFluxExpansion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:58:20.698228+00:00
-- url     : https://prove2.me/theorems/3f381275-d4c1-51a6-8d8f-fd20cc509bd0
-- title:
--   Decomposition of the full nonlinear remainder in $L^2$
-- statement:
--   On the unit interval, let $F$ be an eliminated chemotactic flux derivative profile with an $L^2$ bound $K_FML$, where $K_F,M,L\ge 0$. The data also include $\chi\in\mathbb R$ and a logistic remainder profile $R\in L^2(0,1)$ with $\|R\|_2\le K_RML$ and $K_R\ge 0$. Writing $\mathcal C_n$ for the $n$th cosine coefficient, the bundle requires
--   $$
--   \forall n\in\mathbb N\qquad r_n=\mathcal C_n[-\chi F]+\mathcal C_n[R].
--   $$
--   It defines $K_{\mathrm{chem}}=|\chi|K_F$ and records its nonnegativity as an auxiliary fact.
--
--   The construction supplies the chemotactic and logistic profiles and their respective bounds in a common $L^2$ description of the full modal remainder.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFullNonlinearFluxExpansion.lean, lines 12-70, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f5.hex_83.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionL2
import Definitions.hex_25.hex_56.Def_Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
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
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
structure FullNonlinearRemainderFluxExpansionData
    (rem : ℕ → ℝ) where
  chi : ℝ
  flux : EliminatedFluxDerivativeExpansionL2Data
  Klog : ℝ
  logProfile : ℝ → ℝ
  Klog_nonneg : 0 ≤ Klog
  log_memLp : MemLp logProfile 2 (intervalMeasure 1)
  log_l2 : intervalL2Size logProfile ≤ Klog * flux.bounds.M * flux.bounds.L
  coeff_eq : ∀ n,
    rem n = cosineCoeffs (fun x => -chi * flux.profile x) n +
      cosineCoeffs logProfile n
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
namespace FullNonlinearRemainderFluxExpansionData
def chemConstant {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderFluxExpansionData rem) : ℝ :=
  |H.chi| * H.flux.l2Constant
theorem chemConstant_nonneg {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderFluxExpansionData rem) :
    0 ≤ H.chemConstant :=
  mul_nonneg (abs_nonneg _) H.flux.l2Constant_nonneg
def toL2Data {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderFluxExpansionData rem) :
    FullNonlinearRemainderL2Data rem where
  M := H.flux.bounds.M
  L := H.flux.bounds.L
  Kchem := H.chemConstant
  Klog := H.Klog
  chemProfile := fun x => -H.chi * H.flux.profile x
  logProfile := H.logProfile
  M_nonneg := H.flux.bounds.M_nonneg
  L_nonneg := H.flux.bounds.L_nonneg
  Kchem_nonneg := H.chemConstant_nonneg
  Klog_nonneg := H.Klog_nonneg
  chem_memLp := H.flux.profile_memLp.const_mul (-H.chi)
  log_memLp := H.log_memLp
  chem_l2 := by
    have hcoef : 0 ≤ |H.chi| := abs_nonneg _
    have hprofile := H.flux.intervalL2Size_le
    have hmul := intervalL2Size_le_of_pointwise_mul
      (f := fun x => -H.chi * H.flux.profile x)
      (g := H.flux.profile) (B := |H.chi|) hcoef
      (H.flux.profile_memLp.const_mul (-H.chi)) H.flux.profile_memLp (by
        intro x _
        rw [abs_mul, abs_neg])
    calc
      intervalL2Size (fun x => -H.chi * H.flux.profile x) ≤
          |H.chi| * intervalL2Size H.flux.profile := hmul
      _ ≤ |H.chi| *
          (H.flux.l2Constant * H.flux.bounds.M * H.flux.bounds.L) :=
        mul_le_mul_of_nonneg_left hprofile hcoef
      _ = H.chemConstant * H.flux.bounds.M * H.flux.bounds.L := by
        unfold chemConstant
        ring
  log_l2 := H.log_l2
  coeff_eq := H.coeff_eq
end FullNonlinearRemainderFluxExpansionData
end
end Chemotaxis.Paper3
end


