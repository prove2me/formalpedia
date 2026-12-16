-- Prove2me | Definitions.hex_17.hex_11.Def_Chemotaxis_Paper2_IntervalDomainLogisticWeakH2Conversion
-- name    : Chemotaxis_Paper2_IntervalDomainLogisticWeakH2Conversion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:35:03.925102+00:00
-- url     : https://prove2.me/theorems/1711cd78-7750-5763-96f2-11c0387d9e99
-- title:
--   Weak Neumann regularity of logistic and power sources
-- statement:
--   A weak second-derivative datum in the Neumann cosine formulation transfers from $f$ to $g$ if they agree at every point of $[0,1]$, with the same second-derivative representative $d$. In terms of the cosine coefficients $\mathcal C_k$, the relation is
--   $$
--   \mathcal C_k(d)=-(k\pi)^2\mathcal C_k(f)=-(k\pi)^2\mathcal C_k(g)\qquad(k\ge0).
--   $$
--   For a positive profile agreeing on $[0,1]$ with a cosine series whose eigenvalue-weighted coefficients are absolutely summable, the logistic source has such a weak Neumann datum. Under the corresponding per-slice representation hypotheses and the prescribed continuous time derivatives of the coefficients, the logistic and power sources have continuously differentiable Duhamel coefficients with quadratic spatial coefficient decay. An auxiliary identity identifies the real part of each Neumann resolvent source coefficient with the corresponding cosine coefficient of $\nu w^\gamma$ formed from the zero-extended profile.
--
--   The transfer and the coefficient identity supply the weak spatial regularity and time regularity required for the logistic, power and resolvent source families without a global spatial $C^2$ assumption on the zero extension.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLogisticWeakH2Conversion.lean, lines 48-213, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e8.hex_46.Def_Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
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
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Set Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates (IntervalWeakH2Neumann)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalMildPicardRegularity (logisticSourceFun logisticSourceFun_intervalWeakH2Neumann)
noncomputable section
namespace Chemotaxis.IntervalDomainLogisticWeakH2Conversion
/-- **Weak-H²/Neumann certificate transfers across `[0,1]`-agreement.**  The
certificate uses its function `f` only through the `∫₀¹ cos·f` integral, so two
functions equal on `[0,1]` share it (with the SAME `secondDeriv`). -/
def _root_.Chemotaxis.PDE.IntervalMildSourceDecayEstimates.IntervalWeakH2Neumann.congr_on_Icc
    {f g : ℝ → ℝ} (hf : IntervalWeakH2Neumann f)
    (hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x) :
    IntervalWeakH2Neumann g where
  secondDeriv := hf.secondDeriv
  second_intervalIntegrable := hf.second_intervalIntegrable
  second_abs_integral_bound := hf.second_abs_integral_bound
  weak_cosine_laplacian := fun k => by
    have hint : (∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * g x)
        = ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * f x := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [hfg x hx]
    rw [hint]; exact hf.weak_cosine_laplacian k
/-- **Logistic-source weak-H²/Neumann certificate from the cosine representation.**

For a positive profile `w` whose lift agrees on `[0,1]` with an eigenvalue-summable
cosine series, the logistic source `logisticSourceFun a b α (lift w)` has the
weak-H²/Neumann certificate — built from the genuinely-`C²` cosine series, with NO
global-`C²` hypothesis on the (zero-extended) lift. -/
def logisticSource_intervalWeakH2Neumann_of_eigenvalue_summable
    {a b α : ℝ} {bc : ℕ → ℝ}
    (hbsum : Summable (fun n => unitIntervalCosineEigenvalue n * |bc n|))
    {w : intervalDomainPoint → ℝ}
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x => ∑' n, bc n * cosineMode n x) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift w x) :
    IntervalWeakH2Neumann (logisticSourceFun a b α (intervalDomainLift w)) := by
  have hC2 : ContDiff ℝ 2 (fun x => ∑' n, bc n * cosineMode n x) :=
    Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_contDiff_two hbsum
  have hpos_cs : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < (fun x => ∑' n, bc n * cosineMode n x) x :=
    fun x hx => (hagree hx) ▸ hpos x hx
  have hd0 : deriv (fun x => ∑' n, bc n * cosineMode n x) 0 = 0 :=
    Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_deriv_at_zero hbsum
  have hd1 : deriv (fun x => ∑' n, bc n * cosineMode n x) 1 = 0 :=
    Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_deriv_at_one hbsum
  have hwH2 : IntervalWeakH2Neumann
      (logisticSourceFun a b α (fun x => ∑' n, bc n * cosineMode n x)) :=
    logisticSourceFun_intervalWeakH2Neumann hC2 hpos_cs hd0 hd1
  refine hwH2.congr_on_Icc (fun x hx => ?_)
  simp only [logisticSourceFun]
  rw [hagree hx]
/-- **Representation-based logistic-source `DuhamelSourceTimeC1` producer.**

The additive, representation-fed analogue of
`logisticSource_duhamelSourceTimeC1`: it replaces the global-`C²` spatial data
`(hC2, hN0, hN1)` — which on the zero-extension lift is UNSATISFIABLE — by the
cosine representation `(hbsum, hagree, hpos)` per time slice, supplying the
weak-H²/Neumann certificate through
`logisticSource_intervalWeakH2Neumann_of_eigenvalue_summable`.  The coefficient
decay/zeroth-bound and K1 time-`C¹` data are carried unchanged.

This lets a ledger build the logistic source's `DuhamelSourceTimeC1` from data the
restart cosine representation genuinely supplies, with no global-`C²` hypothesis. -/
noncomputable def logisticSource_duhamelSourceTimeC1_of_representation
    {p : CM2Params} {w : ℝ → intervalDomainPoint → ℝ}
    (bc : ℝ → ℕ → ℝ)
    (hbsum : ∀ σ, Summable (fun n => unitIntervalCosineEigenvalue n * |bc σ n|))
    (hagree : ∀ σ, Set.EqOn (intervalDomainLift (w σ))
        (fun x => ∑' n, bc σ n * cosineMode n x) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ σ, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (w σ) x)
    {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ σ, 0 ≤ σ → ∀ k : ℕ, 1 ≤ k →
      |cosineCoeffs (logisticSourceFun p.a p.b p.α (intervalDomainLift (w σ))) k|
        ≤ C / ((k : ℝ) * Real.pi) ^ 2)
    (ha0 : ∀ σ, 0 ≤ σ →
      |cosineCoeffs (logisticSourceFun p.a p.b p.α (intervalDomainLift (w σ))) 0| ≤ C)
    {adot : ℝ → ℕ → ℝ}
    (hderiv : ∀ σ n, HasDerivAt
      (fun r => cosineCoeffs
        (logisticSourceFun p.a p.b p.α (intervalDomainLift (w r))) n) (adot σ n) σ)
    (hadotcont : ∀ n, Continuous (fun σ => adot σ n))
    {Mdot : ℝ}
    (hMdot : ∀ σ, 0 ≤ σ → ∀ n, |adot σ n| ≤ Mdot) :
    DuhamelSourceTimeC1
      (fun σ n =>
        cosineCoeffs (logisticSourceFun p.a p.b p.α (intervalDomainLift (w σ))) n) :=
  Chemotaxis.IntervalSemigroupNeumann.duhamelSourceTimeC1_of_H2Neumann_timeC1
    (fun σ _hσ =>
      logisticSource_intervalWeakH2Neumann_of_eigenvalue_summable
        (hbsum σ) (hagree σ) (hpos σ))
    hC hdecay hderiv hadotcont hMdot ha0
/-- **Representation-based POWER-source `DuhamelSourceTimeC1` producer.**

The `ν·u^γ` analogue (the resolver-source family behind the ledger's `Hvsrc`
residual), built additively from the cosine representation via the existing
power-source weak-H² adapter `intervalWeakH2Neumann_of_eigenvalue_summable`.
No global-`C²` hypothesis on the lift. -/
noncomputable def powerSource_duhamelSourceTimeC1_of_representation
    {ν γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ) {w : ℝ → intervalDomainPoint → ℝ}
    (bc : ℝ → ℕ → ℝ)
    (hbsum : ∀ σ, Summable (fun n => unitIntervalCosineEigenvalue n * |bc σ n|))
    (hagree : ∀ σ, Set.EqOn (intervalDomainLift (w σ))
        (fun x => ∑' n, bc σ n * cosineMode n x) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ σ, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (w σ) x)
    {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ σ, 0 ≤ σ → ∀ k : ℕ, 1 ≤ k →
      |cosineCoeffs (fun x => ν * intervalDomainLift (w σ) x ^ γ) k|
        ≤ C / ((k : ℝ) * Real.pi) ^ 2)
    (ha0 : ∀ σ, 0 ≤ σ →
      |cosineCoeffs (fun x => ν * intervalDomainLift (w σ) x ^ γ) 0| ≤ C)
    {adot : ℝ → ℕ → ℝ}
    (hderiv : ∀ σ n, HasDerivAt
      (fun r => cosineCoeffs (fun x => ν * intervalDomainLift (w r) x ^ γ) n)
      (adot σ n) σ)
    (hadotcont : ∀ n, Continuous (fun σ => adot σ n))
    {Mdot : ℝ}
    (hMdot : ∀ σ, 0 ≤ σ → ∀ n, |adot σ n| ≤ Mdot) :
    DuhamelSourceTimeC1
      (fun σ n => cosineCoeffs (fun x => ν * intervalDomainLift (w σ) x ^ γ) n) :=
  Chemotaxis.IntervalSemigroupNeumann.duhamelSourceTimeC1_of_H2Neumann_timeC1
    (fun σ _hσ =>
      Chemotaxis.PDE.IntervalMildSourceDecayEstimates.intervalWeakH2Neumann_of_eigenvalue_summable
        hν hγ (hbsum σ) (hagree σ) (hpos σ))
    hC hdecay hderiv hadotcont hMdot ha0
/-- The resolver source coefficient's real part IS the cosine coefficient of the
power source `ν·u^γ` (both are `unitIntervalNeumannCosineCoeff` of the same lifted
function). -/
theorem resolverSourceCoeff_re_eq_cosineCoeffs
    (p : CM2Params) (u : intervalDomainPoint → ℝ) (k : ℕ) :
    (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p u k).re
      = cosineCoeffs (fun x => p.ν * intervalDomainLift u x ^ p.γ) k := by
  simp only [Chemotaxis.PDE.intervalNeumannResolverSourceCoeff, cosineCoeffs,
    Complex.ofReal_re]
/-- **Representation-based resolver-source `DuhamelSourceTimeC1` (the `Hvsrc`
shape).**  The ledger's `Hvsrc` residual
`DuhamelSourceTimeC1 (fun s k => (intervalNeumannResolverSourceCoeff p (D.u s) k).re)`
produced from the cosine representation — no global `C²` of the lift. -/
noncomputable def resolverSource_duhamelSourceTimeC1_of_representation
    (p : CM2Params) {w : ℝ → intervalDomainPoint → ℝ}
    (bc : ℝ → ℕ → ℝ)
    (hbsum : ∀ σ, Summable (fun n => unitIntervalCosineEigenvalue n * |bc σ n|))
    (hagree : ∀ σ, Set.EqOn (intervalDomainLift (w σ))
        (fun x => ∑' n, bc σ n * cosineMode n x) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ σ, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (w σ) x)
    {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ σ, 0 ≤ σ → ∀ k : ℕ, 1 ≤ k →
      |cosineCoeffs (fun x => p.ν * intervalDomainLift (w σ) x ^ p.γ) k|
        ≤ C / ((k : ℝ) * Real.pi) ^ 2)
    (ha0 : ∀ σ, 0 ≤ σ →
      |cosineCoeffs (fun x => p.ν * intervalDomainLift (w σ) x ^ p.γ) 0| ≤ C)
    {adot : ℝ → ℕ → ℝ}
    (hderiv : ∀ σ n, HasDerivAt
      (fun r => cosineCoeffs (fun x => p.ν * intervalDomainLift (w r) x ^ p.γ) n)
      (adot σ n) σ)
    (hadotcont : ∀ n, Continuous (fun σ => adot σ n))
    {Mdot : ℝ}
    (hMdot : ∀ σ, 0 ≤ σ → ∀ n, |adot σ n| ≤ Mdot) :
    DuhamelSourceTimeC1
      (fun s k => (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p (w s) k).re) := by
  have hfam : (fun s k => (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p (w s) k).re)
      = (fun σ n => cosineCoeffs (fun x => p.ν * intervalDomainLift (w σ) x ^ p.γ) n) := by
    funext s k; exact resolverSourceCoeff_re_eq_cosineCoeffs p (w s) k
  rw [hfam]
  exact powerSource_duhamelSourceTimeC1_of_representation p.hν p.hγ bc hbsum hagree hpos
    hC hdecay ha0 hderiv hadotcont hMdot
end Chemotaxis.IntervalDomainLogisticWeakH2Conversion
end
end


