-- Prove2me | Definitions.hex_1c.hex_92.Def_Chemotaxis_Paper2_IntervalResolverWeakLapBound
-- name    : Chemotaxis_Paper2_IntervalResolverWeakLapBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:34.604192+00:00
-- url     : https://prove2.me/theorems/1c92614a-21fd-5ce2-90eb-763f027f6501
-- title:
--   Positive-part source and a weak Neumann Laplacian bound
-- statement:
--   For a density $u$ on $[0,1]$, define $f_+(x)=\nu(\max\{u(x),0\})^\gamma$ and the physical Laplacian expression $L_u=\mu Eu-f_+$, where $Eu$ is the homogeneous Neumann resolvent value. The associated bounds are
--   $$
--   B_0(M)=2\nu M^\gamma\left(\sum_{k=0}^{\infty}\frac{1}{(\mu+(k\pi)^2)^2}\right)^{1/2},\qquad B_\Delta(M)=\mu B_0(M)+\nu M^\gamma.
--   $$
--   If $0\le u(y)\le M$ for every $y\in[0,1]$, then $|f_+(x)|\le\nu M^\gamma$ for every $x\in[0,1]$. If $u$ is also continuous on $[0,1]$, then $|L_u(x)|\le B_\Delta(M)$ for every $x\in[0,1]$.
--
--   The definitions express the Laplacian term through the elliptic equation and give a uniform bound using only the source and resolvent value bounds. The estimate does not require a separate assumption of classical second spatial differentiability.
-- source:
--   Chemotaxis/Paper2/IntervalResolverWeakLapBound.lean, lines 24-93, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_15.hex_69.Def_Chemotaxis_Paper2_IntervalResolverWeakBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalResolverWeakBounds
open scoped Topology BigOperators
noncomputable section
namespace Chemotaxis.IntervalResolverWeakBounds
def resolverPositiveSourceLifted (p : CM2Params)
    (u : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun x => p.ν * (positivePart (intervalDomainLift u x)) ^ p.γ
def resolverLapPhysical (p : CM2Params)
    (u : intervalDomainPoint → ℝ) : intervalDomainPoint → ℝ :=
  fun y => p.μ * intervalNeumannResolverR p u y -
    resolverPositiveSourceLifted p u y.1
def resolverWeakValueBound (p : CM2Params) (M : ℝ) : ℝ :=
  Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) *
    (2 * (p.ν * M ^ p.γ))
def resolverWeakLapBound (p : CM2Params) (M : ℝ) : ℝ :=
  p.μ * resolverWeakValueBound p M + p.ν * M ^ p.γ
theorem resolverPositiveSourceLifted_abs_le_of_bounded
    (p : CM2Params) {u : intervalDomainPoint → ℝ} {M x : ℝ}
    (hlb : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intervalDomainLift u y)
    (hub : ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift u y ≤ M)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |resolverPositiveSourceLifted p u x| ≤ p.ν * M ^ p.γ := by
  have hux_nonneg : 0 ≤ intervalDomainLift u x := hlb x hx
  have hux_le : intervalDomainLift u x ≤ M := hub x hx
  have hpp_eq : positivePart (intervalDomainLift u x) = intervalDomainLift u x :=
    positivePart_eq_self_of_nonneg hux_nonneg
  have hpp_nonneg : 0 ≤ positivePart (intervalDomainLift u x) := positivePart_nonneg _
  have hpp_le : positivePart (intervalDomainLift u x) ≤ M := by
    simpa [hpp_eq] using hux_le
  have hpow_le :
      (positivePart (intervalDomainLift u x)) ^ p.γ ≤ M ^ p.γ := by
    exact Real.rpow_le_rpow hpp_nonneg hpp_le p.hγ.le
  have hsrc_nonneg :
      0 ≤ p.ν * (positivePart (intervalDomainLift u x)) ^ p.γ :=
    mul_nonneg p.hν.le (Real.rpow_nonneg hpp_nonneg _)
  calc
    |resolverPositiveSourceLifted p u x|
        = p.ν * (positivePart (intervalDomainLift u x)) ^ p.γ := by
          simp [resolverPositiveSourceLifted, abs_of_nonneg hsrc_nonneg]
    _ ≤ p.ν * M ^ p.γ :=
          mul_le_mul_of_nonneg_left hpow_le p.hν.le
theorem resolverLapPhysical_abs_le_of_bounded
    (p : CM2Params) {u : intervalDomainPoint → ℝ} {M : ℝ}
    (hUcont : ContinuousOn (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hlb : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intervalDomainLift u y)
    (hub : ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift u y ≤ M)
    (y : intervalDomainPoint) :
    |resolverLapPhysical p u y| ≤ resolverWeakLapBound p M := by
  have hR : |intervalNeumannResolverR p u y| ≤ resolverWeakValueBound p M := by
    simpa [resolverWeakValueBound] using
      resolverValue_sup_le_of_bounded p hUcont hlb hub y
  have hsrc : |resolverPositiveSourceLifted p u y.1| ≤ p.ν * M ^ p.γ :=
    resolverPositiveSourceLifted_abs_le_of_bounded p hlb hub y.2
  calc
    |resolverLapPhysical p u y|
        = |p.μ * intervalNeumannResolverR p u y -
            resolverPositiveSourceLifted p u y.1| := by
          rfl
    _ ≤ |p.μ * intervalNeumannResolverR p u y| +
          |resolverPositiveSourceLifted p u y.1| := abs_sub _ _
    _ = p.μ * |intervalNeumannResolverR p u y| +
          |resolverPositiveSourceLifted p u y.1| := by
          rw [abs_mul, abs_of_pos p.hμ]
    _ ≤ p.μ * resolverWeakValueBound p M + p.ν * M ^ p.γ := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hR p.hμ.le)
            hsrc
    _ = resolverWeakLapBound p M := by
          rfl
end Chemotaxis.IntervalResolverWeakBounds
end
end


